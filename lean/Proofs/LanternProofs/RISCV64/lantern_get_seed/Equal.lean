import LanternReference.GetSeed
import LanternProofs.RISCV64.lantern_get_seed.Linked
import LanternModels.RISCV64
import LanternModels.RISCV64.lantern_get_seedImage
import LanternModels.RISCV64.lantern_get_randao_mixImage
import LanternProofs.RISCV64.Contract
import LanternProofs.RISCV64.Helpers
import LanternProofs.RISCV64.SailDataHelpers
import LanternProofs.RISCV64.lantern_get_randao_mix.Equal
import LanternProofs.RISCV64.lantern_sha256_short.Equal

/-!
RV64GC / LP64D formal equivalence, public-trace non-interference, and non-vacuity proofs
for `lantern_get_seed` (`<fork>.o`, phase0..gloas × 2 presets)
over the pinned `LeanRV64D` Sail model, reusing `LanternProofs.RISCV64.Helpers`,
`LanternProofs.RISCV64.SailDataHelpers`, `lantern_get_randao_mix`, `lantern_sha256_short`.
-/
noncomputable section

namespace Lantern.RISCV64.lantern_get_seed.MixReplay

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
open Lantern.RISCV64.lantern_get_randao_mix
  (CodePlaced instRet dataAccessesAt cpuStep SailWalk HasImage machine
   presetRawBytes presetTextBytes fetchTextBytes tailOff rawByte)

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
    unfold Fits at hfit
    simp only [addr, Lantern.Reference.addr, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : a + 7 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : a < 2 ^ 64)]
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
    (_hfit_e : Fits a.epoch 8) (hal_e : a.epoch % 8 = 0)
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
    unfold Fits at _hfit_e
    simp only [addr, Lantern.Reference.addr, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : a.epoch < 2 ^ 64)]
    exact hal_e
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
    (_hfit_t : Fits targetNat 8) (hal_t : targetNat % 8 = 0)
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
    unfold Fits at _hfit_t
    simp only [addr, Lantern.Reference.addr, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : targetNat < 2 ^ 64)]
    exact hal_t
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
    (_hfit_t : Fits targetNat 8) (hal_t : targetNat % 8 = 0)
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
    unfold Fits at _hfit_t
    simp only [addr, Lantern.Reference.addr, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : targetNat < 2 ^ 64)]
    exact hal_t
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

set_option maxHeartbeats 800000 in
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
      sMid.reg 13#5 = BitVec.ofNat 64 (32 * (u64At m a.epoch % epochsPerHistoricalVector a.preset)) ∧
      sMid.reg 14#5 = addr (a.state + randaoMixesOffset a.preset +
        32 * (u64At m a.epoch % epochsPerHistoricalVector a.preset)) ∧
      sMid.reg 15#5 = e.cpu.reg 15#5 ∧
      sMid.reg 12#5 = addr a.out ∧
      sMid.reg 1#5 = e.cpu.reg 1#5 ∧
      sMid.reg 2#5 = e.cpu.reg 2#5 ∧
      (∀ r ∈ lp64dPreservedRegs, sMid.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      (∀ ev ∈ pfxEvs, ev.sp = e.cpu.reg 2#5) ∧
      Contract.dataBytes e false pfxEvs =
        ((List.range 8).map fun j => addr a.epoch + BitVec.ofNat 64 j).filter (pubFilter e) ∧
      Contract.dataBytes e true pfxEvs = [] ∧
      Contract.calls e pfxEvs = [] ∧
      pfxEvs.length = (match a.preset with | .mainnet => 9 | .minimal => 8) := by
  have hEntCopy := hEnt
  have hImgCopy := hImg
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
  have hs1_15 : s1.reg 15#5 = e.cpu.reg 15#5 := by
    rw [hs1_def, cpuStep_iCldEpoch, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]
  have hs1_12 : s1.reg 12#5 = addr a.out := by
    rw [hs1_def, cpuStep_iCldEpoch, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hA2
  have hs1_1 : s1.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs1_def, cpuStep_iCldEpoch, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]
  have hs1_2 : s1.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs1_def, cpuStep_iCldEpoch, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]
  have hs1_pr : ∀ r ∈ lp64dPreservedRegs, s1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; have ⟨h0, _, hne13, _, _, _⟩ := lp64d_preserved_ne hr
    rw [hs1_def, cpuStep_iCldEpoch, cpuPut_reg_ne _ h0 hne13, cpuAdvance_reg]
  have hda0 : dataAccessesAt e.cpu iCldEpoch = [⟨false, addr a.epoch, 8⟩] := by
    simp [dataAccessesAt, iCldEpoch, hA1]
  let ev0 : Event := ⟨e.cpu.pc, e.cpu.reg 2#5, dataAccessesAt e.cpu iCldEpoch, none⟩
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
    have hs9_pc : s9.pc = e.base + BitVec.ofNat 64 (tailOff .mainnet) := by
      rw [hs9_def, cpuStep_iCaddSrc, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs8_pc, BitVec.add_assoc]; rfl
    have hs9_mem : s9.mem = m := by rw [hs9_def, cpuStep_iCaddSrc, cpuPut_mem, cpuAdvance_mem, hs8_mem]
    have hs9_14 : s9.reg 14#5 = addr (a.state + randaoMixesOffset .mainnet +
        32 * (u64At m a.epoch % epochsPerHistoricalVector .mainnet)) := by
      rw [hs9_def, cpuStep_iCaddSrc, cpuPut_reg_eq _ (by decide), hs8_14, hs8_13]
      exact (BitVec.ofNat_add (a.state + 0x80148) (32 * (u64At m a.epoch % 65536))).symm
    have hs9_13 : s9.reg 13#5 = BitVec.ofNat 64 (32 * (u64At m a.epoch % epochsPerHistoricalVector .mainnet)) := by
      rw [hs9_def, cpuStep_iCaddSrc, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs8_13
    have hs2_15 : s2.reg 15#5 = e.cpu.reg 15#5 := by
      rw [hs2_def, cpuStep_imClui10, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs1_15
    have hs3_15 : s3.reg 15#5 = e.cpu.reg 15#5 := by
      rw [hs3_def, cpuStep_imCaddiM1, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs2_15
    have hs4_15 : s4.reg 15#5 = e.cpu.reg 15#5 := by
      rw [hs4_def, cpuStep_iCand, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs3_15
    have hs5_15 : s5.reg 15#5 = e.cpu.reg 15#5 := by
      rw [hs5_def, cpuStep_imLui80, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs4_15
    have hs6_15 : s6.reg 15#5 = e.cpu.reg 15#5 := by
      rw [hs6_def, cpuStep_iAddi148, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs5_15
    have hs7_15 : s7.reg 15#5 = e.cpu.reg 15#5 := by
      rw [hs7_def, cpuStep_iAddA4, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs6_15
    have hs8_15 : s8.reg 15#5 = e.cpu.reg 15#5 := by
      rw [hs8_def, cpuStep_iCslli5, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs7_15
    have hs9_15 : s9.reg 15#5 = e.cpu.reg 15#5 := by
      rw [hs9_def, cpuStep_iCaddSrc, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs8_15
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
      hb9, hv9, hs9_pc, hs9_mem, hs9_13, hs9_14, hs9_15, hs9_12, hs9_1, hs9_2, hs9_pr, ?_, ?_, ?_, ?_, ?_⟩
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
    have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 (tailOff .minimal) := by
      rw [hs8_def, cpuStep_iCaddSrc, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs7_pc, BitVec.add_assoc]; rfl
    have hs8_mem : s8.mem = m := by rw [hs8_def, cpuStep_iCaddSrc, cpuPut_mem, cpuAdvance_mem, hs7_mem]
    have hs8_14 : s8.reg 14#5 = addr (a.state + randaoMixesOffset .minimal +
        32 * (u64At m a.epoch % epochsPerHistoricalVector .minimal)) := by
      rw [hs8_def, cpuStep_iCaddSrc, cpuPut_reg_eq _ (by decide), hs7_14, hs7_13]
      exact (BitVec.ofNat_add (a.state + 0x1148) (32 * (u64At m a.epoch % 64))).symm
    have hs8_13 : s8.reg 13#5 = BitVec.ofNat 64 (32 * (u64At m a.epoch % epochsPerHistoricalVector .minimal)) := by
      rw [hs8_def, cpuStep_iCaddSrc, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs7_13
    have hs2_15 : s2.reg 15#5 = e.cpu.reg 15#5 := by
      rw [hs2_def, cpuStep_inAddi3f, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs1_15
    have hs3_15 : s3.reg 15#5 = e.cpu.reg 15#5 := by
      rw [hs3_def, cpuStep_iCand, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs2_15
    have hs4_15 : s4.reg 15#5 = e.cpu.reg 15#5 := by
      rw [hs4_def, cpuStep_inClui1, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs3_15
    have hs5_15 : s5.reg 15#5 = e.cpu.reg 15#5 := by
      rw [hs5_def, cpuStep_iAddi148, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs4_15
    have hs6_15 : s6.reg 15#5 = e.cpu.reg 15#5 := by
      rw [hs6_def, cpuStep_iAddA4, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs5_15
    have hs7_15 : s7.reg 15#5 = e.cpu.reg 15#5 := by
      rw [hs7_def, cpuStep_iCslli5, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs6_15
    have hs8_15 : s8.reg 15#5 = e.cpu.reg 15#5 := by
      rw [hs8_def, cpuStep_iCaddSrc, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs7_15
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
      hb8, hv8, hs8_pc, hs8_mem, hs8_13, hs8_14, hs8_15, hs8_12, hs8_1, hs8_2, hs8_pr, ?_, ?_, ?_, ?_, ?_⟩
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

theorem replay_board (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hEnt : spec.entry m a) (hImg : HasImage e a.preset)
    (hAdm : Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m) :
    ∃ mf f evs, SailWalk e.canRead e.sail e.cpu mf f evs ∧ ScalarBoard mf ∧
      f.reg 13#5 = BitVec.ofNat 64 (32 * (u64At m a.epoch % epochsPerHistoricalVector a.preset)) ∧
      f.reg 14#5 = addr (a.state + randaoMixesOffset a.preset +
        32 * (u64At m a.epoch % epochsPerHistoricalVector a.preset)) ∧
      f.reg 15#5 = e.cpu.reg 15#5 ∧
      f.reg 16#5 = read64Mem m (addr (a.state + randaoMixesOffset a.preset +
        32 * (u64At m a.epoch % epochsPerHistoricalVector a.preset) + 16)) ∧
      f.reg 17#5 = read64Mem m (addr (a.state + randaoMixesOffset a.preset +
        32 * (u64At m a.epoch % epochsPerHistoricalVector a.preset) + 24)) := by
  have hEntCopy := hEnt
  have hImgCopy := hImg
  rcases hImg with ⟨hText, _hEntOff, _hViewProp, hBoardProp, hPlacedProp, hImgProp, _hExecRun⟩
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
  obtain ⟨mMid, sMid, pfxEvs, hPfxWalk, hbMid, hvMid, hMidPc, hMidMem, hMid13, hMid14, hMid15, hMid12,
      hMid1, hMid2, hMidPr, hpfxSp, hpfxRd, hpfxWr, hpfxCl, hpfxLen⟩ :=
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
  obtain ⟨mf, hst9, hbf, hvf⟩ :=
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
  have hst6_13 : st6.reg 13#5 = BitVec.ofNat 64 (32 * (u64At m a.epoch % epochsPerHistoricalVector a.preset)) := by
    rw [hst6_def, cpuStep_it5, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg,
        hst5_def, cpuStep_it4, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]
    have h4 : st4.reg 13#5 = st3.reg 13#5 := by rw [hst4_def, cpuStep_it3]; rfl
    have h3 : st3.reg 13#5 = st2.reg 13#5 := by rw [hst3_def, cpuStep_it2]; rfl
    rw [h4, h3, hst2_def, cpuStep_it1, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg,
        hst1_def, cpuStep_it0, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]
    exact hMid13
  have hf_13 : f.reg 13#5 = BitVec.ofNat 64 (32 * (u64At m a.epoch % epochsPerHistoricalVector a.preset)) := by
    rw [hf_def, cpuStep_it9]
    have h9 : ({ st9 with pc := st9.reg 1#5 &&& ~~~(1 : Addr) } : CPU).reg 13#5 = st9.reg 13#5 := rfl
    rw [h9, hst9_def, cpuStep_it8, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]
    have h8 : st8.reg 13#5 = st7.reg 13#5 := by rw [hst8_def, cpuStep_it7]; rfl
    have h7 : st7.reg 13#5 = st6.reg 13#5 := by rw [hst7_def, cpuStep_it6]; rfl
    rw [h8, h7]; exact hst6_13
  have hf_14 : f.reg 14#5 = addr src := by
    rw [hf_def, cpuStep_it9]
    have h9 : ({ st9 with pc := st9.reg 1#5 &&& ~~~(1 : Addr) } : CPU).reg 14#5 = st9.reg 14#5 := rfl
    rw [h9, hst9_def, cpuStep_it8, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]
    have h8 : st8.reg 14#5 = st7.reg 14#5 := by rw [hst8_def, cpuStep_it7]; rfl
    have h7 : st7.reg 14#5 = st6.reg 14#5 := by rw [hst7_def, cpuStep_it6]; rfl
    rw [h8, h7, hst6_def, cpuStep_it5, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]
    exact hst5_14
  have hst6_15 : st6.reg 15#5 = e.cpu.reg 15#5 := by
    rw [hst6_def, cpuStep_it5, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg,
        hst5_def, cpuStep_it4, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]
    have h4 : st4.reg 15#5 = st3.reg 15#5 := by rw [hst4_def, cpuStep_it3]; rfl
    have h3 : st3.reg 15#5 = st2.reg 15#5 := by rw [hst3_def, cpuStep_it2]; rfl
    rw [h4, h3, hst2_def, cpuStep_it1, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg,
        hst1_def, cpuStep_it0, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]
    exact hMid15
  have hf_15 : f.reg 15#5 = e.cpu.reg 15#5 := by
    rw [hf_def, cpuStep_it9]
    have h9 : ({ st9 with pc := st9.reg 1#5 &&& ~~~(1 : Addr) } : CPU).reg 15#5 = st9.reg 15#5 := rfl
    rw [h9, hst9_def, cpuStep_it8, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]
    have h8 : st8.reg 15#5 = st7.reg 15#5 := by rw [hst8_def, cpuStep_it7]; rfl
    have h7 : st7.reg 15#5 = st6.reg 15#5 := by rw [hst7_def, cpuStep_it6]; rfl
    rw [h8, h7]; exact hst6_15
  have hf_16 : f.reg 16#5 = v2 := by
    rw [hf_def, cpuStep_it9]
    have h9 : ({ st9 with pc := st9.reg 1#5 &&& ~~~(1 : Addr) } : CPU).reg 16#5 = st9.reg 16#5 := rfl
    rw [h9, hst9_def, cpuStep_it8, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]
    have h8 : st8.reg 16#5 = st7.reg 16#5 := by rw [hst8_def, cpuStep_it7]; rfl
    have h7 : st7.reg 16#5 = st6.reg 16#5 := by rw [hst7_def, cpuStep_it6]; rfl
    rw [h8, h7]; exact hst6_16
  have hf_17 : f.reg 17#5 = v3 := by
    rw [hf_def, cpuStep_it9]
    have h9 : ({ st9 with pc := st9.reg 1#5 &&& ~~~(1 : Addr) } : CPU).reg 17#5 = st9.reg 17#5 := rfl
    rw [h9, hst9_def, cpuStep_it8, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]
    have h8 : st8.reg 17#5 = st7.reg 17#5 := by rw [hst8_def, cpuStep_it7]; rfl
    rw [h8]; exact hst7_17
  have hWalk : SailWalk e.canRead e.sail e.cpu mf f evs := hPfxWalk mf f tailEvs hTailWalk
  exact ⟨mf, f, evs, hWalk, hbf, hf_13, hf_14, hf_15, hf_16, hf_17⟩

end Lantern.RISCV64.lantern_get_seed.MixReplay


namespace Lantern.RISCV64.lantern_get_seed

open LeanRV64D
open LeanRV64D.Functions
open Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models
open Lantern.Models.RISCV64
open Lantern.Models.RISCV64.lantern_get_seed
open Lantern.Reference
open Lantern.Reference.GetSeed
open Lantern.Reference.GetRandaoMix (epochsPerHistoricalVector)
open Lantern.Contract
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem

abbrev spec := Lantern.Reference.GetSeed.spec
abbrev randaoMixSpec := Lantern.Reference.GetRandaoMix.spec
abbrev RandaoMixArgs := Lantern.Reference.GetRandaoMix.Args
abbrev shaShortSpec := Lantern.Reference.Sha256Short.spec
abbrev ShaShortArgs := Lantern.Reference.Sha256Short.Args

def argsList (a : Args) : List Nat := GetSeed.argsList a

/-! ## Section 1: Relocated Code Image & Stack Bound -/

private abbrev codeSize := seedCodeSize
private abbrev callerFetchSize := seedFetchSize
def stackBoundVal : Nat := 736
private abbrev CodeLoaded (p : Preset) (l : Layout) (m : Lantern.Reference.Memory) :=
  LoadedSeed l p m

def expectedHalfAt (l : Layout) (p : Preset) (off : Nat) : BitVec 16 :=
  (linkedSeedBytes l p)[off + 1]! ++ (linkedSeedBytes l p)[off]!

def expectedWordAt (l : Layout) (p : Preset) (off : Nat) : BitVec 32 :=
  seedWord l p off

private theorem bv_ofNat_add (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  simp [BitVec.ofNat_add]

private theorem staticHalf (l : Layout) (p : Preset) (off : Nat)
    (hb : off + 1 < 0x0e ∨ 0x12 ≤ off)
    (hm : off + 1 < 0x2a ∨ 0x32 ≤ off)
    (hs : off + 1 < 0x5e ∨ 0x66 ≤ off) :
    expectedHalfAt l p off = (seedObjectBytes p)[off + 1]! ++ (seedObjectBytes p)[off]! := by
  simp only [expectedHalfAt, staticSeedByte l p _ (by omega : off < 0x0e ∨ 0x12 ≤ off)
    (by omega : off < 0x2a ∨ 0x32 ≤ off) (by omega : off < 0x5e ∨ 0x66 ≤ off),
    staticSeedByte l p (off + 1) (by omega) (by omega) (by omega)]

private theorem staticWord (l : Layout) (p : Preset) (off : Nat)
    (hb : off + 3 < 0x0e ∨ 0x12 ≤ off)
    (hm : off + 3 < 0x2a ∨ 0x32 ≤ off)
    (hs : off + 3 < 0x5e ∨ 0x66 ≤ off) :
    expectedWordAt l p off =
      (((seedObjectBytes p)[off + 3]! ++ (seedObjectBytes p)[off + 2]!) ++
        (seedObjectBytes p)[off + 1]!) ++ (seedObjectBytes p)[off]! := by
  dsimp only [expectedWordAt, seedWord]
  rw [staticSeedByte l p off (by omega) (by omega) (by omega),
    staticSeedByte l p (off + 1) (by omega) (by omega) (by omega),
    staticSeedByte l p (off + 2) (by omega) (by omega) (by omega),
    staticSeedByte l p (off + 3) (by omega) (by omega) (by omega)]

private theorem readValue2_at {p : Preset} {l : Layout} {mem : Lantern.Reference.Memory} {off : Nat}
    (hload : CodeLoaded p l mem) (hfit : off + 2 ≤ codeSize) :
    readValue mem (l.caller + BitVec.ofNat 64 off) 2 = expectedHalfAt l p off :=
  readValue_code_2 (⟨0#64, fun _ => 0#64, mem⟩ : CPU) l.caller codeSize
    (fun i => (linkedSeedBytes l p)[i]!) off (by omega) hload.caller

private theorem readValue4_at {p : Preset} {l : Layout} {mem : Lantern.Reference.Memory} {off : Nat}
    (hload : CodeLoaded p l mem) (hfit : off + 4 ≤ codeSize) :
    readValue mem (l.caller + BitVec.ofNat 64 off) 4 = expectedWordAt l p off :=
  readValue_code_4 (⟨0#64, fun _ => 0#64, mem⟩ : CPU) l.caller codeSize
    (fun i => (linkedSeedBytes l p)[i]!) off (by omega) hload.caller

private theorem fullWidth {l : Layout} {p : Preset} {off : Nat} {word : BitVec 32}
    (hw : expectedWordAt l p off = word) (htag : word.extractLsb' 0 2 = 3#2) :
    isRVC (expectedHalfAt l p off) = false := by
  have h := seedHalf_eq_extract l p off
  change (expectedWordAt l p off).extractLsb' 0 16 = expectedHalfAt l p off at h
  rw [← h, hw]
  change Bool.not ((word.extractLsb' 0 16).extractLsb' 0 2 == 3#2) = false
  rw [BitVec.extractLsb'_extractLsb'_of_le (by decide)]
  simp only [htag, beq_self_eq_true]
  rfl

private theorem callUpper_tag (disp : Addr) : (callUpper disp).extractLsb' 0 2 = 3#2 := by
  unfold callUpper
  rw [BitVec.extractLsb'_append_eq_of_add_le (by decide)]
  rfl

private theorem callLower_tag (disp : Addr) : (callLower disp).extractLsb' 0 2 = 3#2 := by
  unfold callLower
  rw [BitVec.extractLsb'_append_eq_of_add_le (by decide)]
  rfl

private theorem readValue2_of_word {p : Preset} {l : Layout} {mem : Lantern.Reference.Memory} {off : Nat}
    (hload : CodeLoaded p l mem) (hfit : off + 4 ≤ codeSize) :
    readValue mem (l.caller + BitVec.ofNat 64 off) 2 = expectedHalfAt l p off :=
  readValue2_at hload (by omega)

/-! ## Section 2: Instruction Constants & Exact Sail Decodes -/

abbrev i_00  : instruction := .Make_instruction_C (.C_ADDI16SP 0x39#6)
abbrev i_02  : instruction := .Make_instruction_C (.C_SDSP (12#6, .Regidx 1#5))
abbrev i_04  : instruction := .Make_instruction_L (.LOAD (0#12, .Regidx 11#5, .Regidx 5#5, false, 8))
abbrev im_08 : instruction := .Make_instruction_U
  (.UTYPE ((0x10#6 : BitVec 6).signExtend 20, .Regidx 6#5, .LUI))
abbrev iSubtract : instruction := .Make_instruction_C (.C_ADDI (0x3e#6, .Regidx 6#5))
abbrev in_08 : instruction := .Make_instruction_I (.ITYPE (0x040#12, .Regidx 0#5, .Regidx 6#5, .ADDI))
abbrev i_0c  : instruction := .Make_instruction_C (.C_ADD (.Regidx 6#5, .Regidx 5#5))
abbrev i_0e  : instruction := .Make_instruction_B (.BTYPE (94#13, .Regidx 5#5, .Regidx 6#5, .BLTU))
abbrev i_12  : instruction := .Make_instruction_C (.C_SDSP (6#6, .Regidx 6#5))
abbrev i_14  : instruction := .Make_instruction_C (.C_SDSP (7#6, .Regidx 13#5))
abbrev i_16  : instruction := .Make_instruction_L (.LOAD (0#12, .Regidx 12#5, .Regidx 6#5, false, 4))
abbrev i_1a  : instruction := .Make_instruction_C (.C_SWSP (0#6, .Regidx 6#5))
abbrev i_1c  : instruction := .Make_instruction_C (.C_SWSP (1#6, .Regidx 5#5))
abbrev i_1e  : instruction := .Make_instruction_S (.SHIFTIOP (32#6, .Regidx 5#5, .Regidx 5#5, .SRLI))
abbrev i_22  : instruction := .Make_instruction_C (.C_SWSP (2#6, .Regidx 5#5))
abbrev i_24  : instruction := .Make_instruction_C (.C_ADDI4SPN (.Cregidx 3#3, 12#8))
abbrev i_26  : instruction := .Make_instruction_C (.C_ADDI4SPN (.Cregidx 4#3, 16#8))
abbrev seedAuipc (disp : Addr) : instruction :=
  .Make_instruction_U (.UTYPE (relocationHigh disp, .Regidx 1#5, .AUIPC))
abbrev seedJalr (disp : Addr) : instruction :=
  .Make_instruction_J (.JALR (relocationLow disp, .Regidx 1#5, .Regidx 1#5))
abbrev i_lwsp (uimm : BitVec 6) : instruction := .Make_instruction_C (.C_LWSP (uimm, .Regidx 5#5))
abbrev i_swsp (uimm : BitVec 6) : instruction := .Make_instruction_C (.C_SWSP (uimm, .Regidx 5#5))
abbrev i_50  : instruction := .Make_instruction_C (.C_MV (.Regidx 10#5, .Regidx 2#5))
abbrev i_52  : instruction := .Make_instruction_I (.ITYPE (44#12, .Regidx 0#5, .Regidx 11#5, .ADDI))
abbrev seedStoreLength : instruction := .Make_instruction_C (.C_SDSP (6#6, .Regidx 11#5))
abbrev i_56  : instruction := .Make_instruction_C (.C_LDSP (7#6, .Regidx 12#5))
abbrev i_58  : instruction := .Make_instruction_U (.UTYPE (0#20, .Regidx 1#5, .AUIPC))
abbrev i_5c  : instruction := .Make_instruction_J (.JALR (88#12, .Regidx 1#5, .Regidx 1#5))
abbrev i_60  : instruction := .Make_instruction_C (.C_LDSP (12#6, .Regidx 1#5))
abbrev i_62  : instruction := .Make_instruction_C (.C_ADDI16SP 7#6)
abbrev i_64  : instruction := .Make_instruction_C (.C_JR (.Regidx 1#5))
abbrev i_66  : instruction := .Make_instruction_C (.C_LI (4#6, .Regidx 10#5))

private theorem reg_dec (w : BitVec 5) (s : SailMachine) :
    (encdec_reg_backwards w).run s = .ok (.Regidx (Sail.BitVec.extractLsb w 4 0)) s := rfl

private theorem decode_zero_reg : zreg = .Regidx 0#5 := rfl
private theorem decode_reg_beq (r q : BitVec 5) : ((.Regidx r : regidx) == .Regidx q) = (r == q) := rfl
private theorem decode_reg_bne (r q : BitVec 5) : ((.Regidx r : regidx) != .Regidx q) = (r != q) := rfl

private theorem run_currentlyEnabled_zca (s : SailMachine)
    (hm : s.regs.get? .misa = some 0x800000000014112d) :
    (currentlyEnabled .Ext_Zca).run s = .ok true s := by
  have hc : (currentlyEnabled .Ext_C).run s = .ok true s := by
    rw [currentlyEnabled.eq_def]
    simp [hartSupports, run_map, run_andM, Functions.xlen, Functions.not, run_readRegister s hm]
    rfl
  rw [currentlyEnabled.eq_def]
  simp [hc, hartSupports, run_andM, run_map]

private theorem run_currentlyEnabled_pause (s : SailMachine) :
    (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
  simp [currentlyEnabled, hartSupports]

private theorem run_currentlyEnabled_zicfilp (s : SailMachine)
    (hp : s.regs.get? .cur_privilege = some .Machine) (hs : s.regs.get? .mseccfg = some 0) :
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s := by
  have hcsr : (currentlyEnabled .Ext_Zicsr).run s = .ok true s := by
    rw [currentlyEnabled.eq_def]; simp [hartSupports]
  have hlpe : (get_xLPE .Machine).run s = .ok false s := by
    rw [get_xLPE.eq_def]
    simp only [run_bind, run_readRegister s hs, run_pure]
    rfl
  rw [currentlyEnabled.eq_def]
  simp [hcsr, hlpe, run_readRegister s hp, hartSupports, run_andM]

set_option linter.unusedSimpArgs false in
private theorem dec16_part1 (s : SailMachine) (hm : s.regs.get? .misa = some 0x800000000014112d) :
    (ext_decode_compressed 0x7159#16).run s = .ok i_00 s ∧
    (ext_decode_compressed 0xf086#16).run s = .ok i_02 s ∧
    (ext_decode_compressed 0x6341#16).run s = .ok (.Make_instruction_C (.C_LUI (0x10#6, .Regidx 6#5))) s ∧
    (ext_decode_compressed 0x1379#16).run s = .ok iSubtract s ∧
    (ext_decode_compressed 0x9316#16).run s = .ok i_0c s ∧
    (ext_decode_compressed 0xf81a#16).run s = .ok i_12 s ∧
    (ext_decode_compressed 0xfc36#16).run s = .ok i_14 s ∧
    (ext_decode_compressed 0xc01a#16).run s = .ok i_1a s ∧
    (ext_decode_compressed 0xc216#16).run s = .ok i_1c s ∧
    (ext_decode_compressed 0xc416#16).run s = .ok i_22 s ∧
    (ext_decode_compressed 0x180c#16).run s = .ok i_24 s ∧
    (ext_decode_compressed 0x0090#16).run s = .ok i_26 s := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (
    change (encdec_compressed_backwards _).run s = _
    unfold encdec_compressed_backwards
    simp (config := {decide := true}) [run_andM, reg_dec, decode_zero_reg, sp, zero_extend, Sail.BitVec.zeroExtend, decode_reg_bne,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_creg_backwards,
      run_currentlyEnabled_zca s hm])

set_option linter.unusedSimpArgs false in
private theorem dec16_part2 (s : SailMachine) (hm : s.regs.get? .misa = some 0x800000000014112d) :
    (ext_decode_compressed 0x850a#16).run s = .ok i_50 s ∧
    (ext_decode_compressed 0x7662#16).run s = .ok i_56 s ∧
    (ext_decode_compressed 0x7086#16).run s = .ok i_60 s ∧
    (ext_decode_compressed 0x6165#16).run s = .ok i_62 s ∧
    (ext_decode_compressed 0x8082#16).run s = .ok i_64 s ∧
    (ext_decode_compressed 0x4511#16).run s = .ok i_66 s := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (
    change (encdec_compressed_backwards _).run s = _
    unfold encdec_compressed_backwards
    simp (config := {decide := true}) [run_andM, reg_dec, decode_zero_reg, sp, zero_extend, Sail.BitVec.zeroExtend, decode_reg_bne,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_creg_backwards,
      run_currentlyEnabled_zca s hm])

set_option linter.unusedSimpArgs false in
private theorem dec16_copy (s : SailMachine) (hm : s.regs.get? .misa = some 0x800000000014112d)
    (k : Nat) (hk : k < 8) :
    (ext_decode_compressed (BitVec.ofNat 16 (0x4286 + 0x10 * k))).run s = .ok (i_lwsp (BitVec.ofNat 6 (16 + k))) s ∧
    (ext_decode_compressed (BitVec.ofNat 16 (0xc616 + 0x200 * k))).run s = .ok (i_swsp (BitVec.ofNat 6 (3 + k))) s := by
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  exact ⟨by
    change (encdec_compressed_backwards _).run s = _
    unfold encdec_compressed_backwards
    simp (config := {decide := true}) [run_andM, reg_dec, decode_zero_reg, sp, zero_extend, Sail.BitVec.zeroExtend, decode_reg_bne,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_currentlyEnabled_zca s hm],
   by
    change (encdec_compressed_backwards _).run s = _
    unfold encdec_compressed_backwards
    simp (config := {decide := true}) [run_andM, reg_dec, decode_zero_reg, sp, zero_extend, Sail.BitVec.zeroExtend, decode_reg_bne,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_currentlyEnabled_zca s hm]⟩

set_option linter.unusedSimpArgs false in
private theorem decodeLengthStore (s : SailMachine)
    (hm : s.regs.get? .misa = some 0x800000000014112d) :
    (ext_decode_compressed 0xf82e#16).run s = .ok seedStoreLength s := by
  change (encdec_compressed_backwards _).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, reg_dec, decode_zero_reg, sp, zero_extend,
    Sail.BitVec.zeroExtend, decode_reg_bne, Functions.xlen, Sail.BitVec.extractLsb,
    BitVec.extractLsb, encdec_creg_backwards, run_currentlyEnabled_zca s hm]

set_option maxRecDepth 16384 in
set_option linter.unusedSimpArgs false in
private theorem dec32_04 (s : SailMachine)
    (hp : s.regs.get? .cur_privilege = some .Machine) (hs : s.regs.get? .mseccfg = some 0) :
    (ext_decode 0x0005b283#32).run s = .ok i_04 s := by
  change (encdec_backwards _).run s = _; unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM_pure, run_orM_pure, run_andM, run_orM,
    reg_dec, decode_zero_reg, decode_reg_beq, decode_reg_bne, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, width_enc_backwards,
    run_currentlyEnabled_pause s, run_currentlyEnabled_zicfilp s hp hs]

set_option maxRecDepth 16384 in
set_option linter.unusedSimpArgs false in
private theorem dec32_n08 (s : SailMachine)
    (hp : s.regs.get? .cur_privilege = some .Machine) (hs : s.regs.get? .mseccfg = some 0) :
    (ext_decode 0x04000313#32).run s = .ok in_08 s := by
  change (encdec_backwards _).run s = _; unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM_pure, run_orM_pure, run_andM, run_orM,
    reg_dec, decode_zero_reg, decode_reg_beq, decode_reg_bne, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_iop_backwards,
    run_currentlyEnabled_pause s, run_currentlyEnabled_zicfilp s hp hs]

set_option maxRecDepth 16384 in
set_option linter.unusedSimpArgs false in
private theorem dec32_m08 (s : SailMachine)
    (hp : s.regs.get? .cur_privilege = some .Machine) (hs : s.regs.get? .mseccfg = some 0) :
    (ext_decode 0x00010337#32).run s = .ok im_08 s := by
  change (encdec_backwards _).run s = _; unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM_pure, run_orM_pure, run_andM, run_orM,
    reg_dec, decode_zero_reg, decode_reg_beq, decode_reg_bne, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_uop_backwards,
    run_currentlyEnabled_pause s, run_currentlyEnabled_zicfilp s hp hs]

set_option maxRecDepth 16384 in
set_option linter.unusedSimpArgs false in
private theorem dec32_0e (s : SailMachine)
    (hp : s.regs.get? .cur_privilege = some .Machine) (hs : s.regs.get? .mseccfg = some 0) :
    (ext_decode 0x04536f63#32).run s = .ok i_0e s := by
  change (encdec_backwards _).run s = _; unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM_pure, run_orM_pure, run_andM, run_orM,
    reg_dec, decode_zero_reg, decode_reg_beq, decode_reg_bne, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    run_currentlyEnabled_pause s, run_currentlyEnabled_zicfilp s hp hs]

set_option maxRecDepth 16384 in
set_option linter.unusedSimpArgs false in
private theorem dec32_16 (s : SailMachine)
    (hp : s.regs.get? .cur_privilege = some .Machine) (hs : s.regs.get? .mseccfg = some 0) :
    (ext_decode 0x00062303#32).run s = .ok i_16 s := by
  change (encdec_backwards _).run s = _; unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM_pure, run_orM_pure, run_andM, run_orM,
    reg_dec, decode_zero_reg, decode_reg_beq, decode_reg_bne, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, width_enc_backwards,
    run_currentlyEnabled_pause s, run_currentlyEnabled_zicfilp s hp hs]

set_option maxRecDepth 16384 in
set_option linter.unusedSimpArgs false in
private theorem dec32_1e (s : SailMachine)
    (hp : s.regs.get? .cur_privilege = some .Machine) (hs : s.regs.get? .mseccfg = some 0) :
    (ext_decode 0x0202d293#32).run s = .ok i_1e s := by
  change (encdec_backwards _).run s = _; unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM_pure, run_orM_pure, run_andM, run_orM,
    reg_dec, decode_zero_reg, decode_reg_beq, decode_reg_bne, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_sop_backwards,
    run_currentlyEnabled_pause s, run_currentlyEnabled_zicfilp s hp hs]

set_option maxRecDepth 16384 in
set_option linter.unusedSimpArgs false in
private theorem dec32_calls (s : SailMachine)
    (hp : s.regs.get? .cur_privilege = some .Machine) (hs : s.regs.get? .mseccfg = some 0) :
    (ext_decode 0x00000097#32).run s =
      .ok (.Make_instruction_U (.UTYPE (0#20, .Regidx 1#5, .AUIPC))) s ∧
    (ext_decode 0x048080e7#32).run s =
      .ok (.Make_instruction_J (.JALR (72#12, .Regidx 1#5, .Regidx 1#5))) s ∧
    (ext_decode 0x02c00593#32).run s = .ok i_52 s ∧
    (ext_decode 0x058080e7#32).run s = .ok i_5c s := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (
    change (encdec_backwards _).run s = _; unfold encdec_backwards
    simp (config := {decide := true}) [run_map, run_andM_pure, run_orM_pure, run_andM, run_orM,
      reg_dec, decode_zero_reg, decode_reg_beq, decode_reg_bne, Functions.xlen,
      Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_iop_backwards, encdec_uop_backwards,
      run_currentlyEnabled_pause s, run_currentlyEnabled_zicfilp s hp hs])

/-! ## Section 3: Sail Helpers (`store32Mem`, `LOAD4`, `STORE4`, `JALR`, `LUI_c`, `retire_store_8`) -/


private theorem addr_toNat_lt32 {n : Nat} (hn : n < 2 ^ 64) : (addr n).toNat = n := by
  simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

def store32Mem (m : Lantern.Reference.Memory) (a : Addr) (v : BitVec 32) :
    Lantern.Reference.Memory := fun p =>
  if p = a + 3#64 then v.extractLsb' 24 8
  else if p = a + 2#64 then v.extractLsb' 16 8
  else if p = a + 1#64 then v.extractLsb' 8 8
  else if p = a then v.extractLsb' 0 8
  else m p

private theorem write32Mem_eq_byteList (m : Lantern.Reference.Memory) (a : Addr) (v : BitVec 32) :
    ∀ p, writeByteList m (storeBytes (n := 4) a v) p = store32Mem m a v p := by
  intro p
  have ha (i : Nat) : BitVec.ofNat 64 (a.toNat + i) = a + BitVec.ofNat 64 i := by
    simp [BitVec.ofNat_add]
  simp [writeByteList, storeBytes, List.ofFn_succ, writeMem1, ha, store32Mem]

private theorem write32Mem_agrees {canRead : Addr → Nat → Bool} (m : Lantern.Reference.Memory)
    (s : SailMachine) (a : Addr) (v : BitVec 32) (agree : RAMAgrees canRead m s)
    (within : a.toNat + 4 ≤ 2 ^ 64) :
    RAMAgrees canRead (store32Mem m a v) (putByteList s (storeBytes (n := 4) a v)) := by
  intro p hp
  rw [← write32Mem_eq_byteList m a v p]
  exact storeBytes_agrees m s a 4 v agree within p hp

private theorem addr_within_sub4 {base off j len : Nat} (hFits : base + len ≤ 2 ^ 64)
    (hOff : off + 4 ≤ len) (hj : j < 4) :
    Within base len (addr (base + off) + BitVec.ofNat 64 j) := by
  have hEq : addr (base + off) + BitVec.ofNat 64 j = addr (base + off + j) := by
    apply BitVec.eq_of_toNat_eq
    simp [addr, BitVec.toNat_add, Nat.mod_add_mod, Nat.add_assoc]
  rw [hEq]
  simp only [Within, addr, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

private theorem store32Mem_outside (m : Lantern.Reference.Memory) (base : Nat) (v : BitVec 32)
    (hfit : Fits base 4) (p : Address) (hnot : ¬Within base 4 p) :
    store32Mem m (addr base) v p = m p := by
  have heq : ∀ j < 4, p ≠ addr base + BitVec.ofNat 64 j := fun j hj heqp => by
    apply hnot
    rw [heqp]
    simpa only [Nat.add_zero] using addr_within_sub4 hfit (off := 0) (by omega) hj
  have h0 := heq 0 (by omega); have h1 := heq 1 (by omega)
  have h2 := heq 2 (by omega); have h3 := heq 3 (by omega)
  simp only [BitVec.add_zero] at h0
  simp [store32Mem, h0, h1, h2, h3]

private theorem store32Mem_byte (m : Lantern.Reference.Memory) (base : Nat) (v : BitVec 32)
    (hfit : Fits base 4) (j : Nat) (hj : j < 4) :
    store32Mem m (addr base) v (addr (base + j)) = v.extractLsb' (8 * j) 8 := by
  have hnat : ∀ k < 4, (addr base + BitVec.ofNat 64 k).toNat = base + k := fun k hk => by
    rw [addr_add_nat base k (by unfold Fits at hfit; omega)]
    exact addr_toNat_lt32 (by unfold Fits at hfit; omega)
  have hne : ∀ k < 4, k ≠ j → addr (base + j) ≠ addr base + BitVec.ofNat 64 k := by
    intro k hk hkj heq
    have h1 := congrArg BitVec.toNat heq
    rw [hnat k hk, addr_toNat_lt32 (by unfold Fits at hfit; omega)] at h1
    omega
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
  · have h3 := hne 3 (by omega) (by omega)
    have h2 := hne 2 (by omega) (by omega)
    have h1 := hne 1 (by omega) (by omega)
    have ha0 : addr (base + 0) = addr base := by simp
    rw [ha0] at h3 h2 h1 ⊢
    simp only [store32Mem, h3, h2, h1, ↓reduceIte]
  · have h3 := hne 3 (by omega) (by omega)
    have h2 := hne 2 (by omega) (by omega)
    have ha1 : addr (base + 1) = addr base + 1#64 := (addr_add_nat base 1 (by unfold Fits at hfit; omega)).symm
    rw [ha1] at h3 h2 ⊢
    simp only [store32Mem, h3, h2, ↓reduceIte]
  · have h3 := hne 3 (by omega) (by omega)
    have ha2 : addr (base + 2) = addr base + 2#64 := (addr_add_nat base 2 (by unfold Fits at hfit; omega)).symm
    rw [ha2] at h3 ⊢
    simp only [store32Mem, h3, ↓reduceIte]
  · have ha3 : addr (base + 3) = addr base + 3#64 := (addr_add_nat base 3 (by unfold Fits at hfit; omega)).symm
    rw [ha3]
    simp only [store32Mem, ↓reduceIte]

private theorem extractLsb_read32Mem (m : Lantern.Reference.Memory) (src : Nat) (hfit : Fits src 4)
    (j : Nat) (hj : j < 4) :
    (read32Mem m (addr src)).extractLsb' (8 * j) 8 = m (addr (src + j)) := by
  have hAddr : ∀ k < 4, addr src + BitVec.ofNat 64 k = addr (src + k) := fun k hk =>
    addr_add_nat src k (by unfold Fits at hfit; omega)
  simp only [read32Mem]
  rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, hAddr 1 (by omega),
    show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, hAddr 2 (by omega),
    show (3#64 : BitVec 64) = BitVec.ofNat 64 3 from rfl, hAddr 3 (by omega)]
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  simp only [BitVec.append_eq, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
  · simp [hb]
  · simp [hb, show ¬(8 + b < 8) by omega]
  · simp [hb, show ¬(16 + b < 8) by omega, show ¬(16 + b - 8 < 8) by omega,
      show 16 + b - 8 - 8 = b by omega]
  · simp [hb, show ¬(24 + b < 8) by omega, show ¬(24 + b - 8 < 8) by omega,
      show ¬(24 + b - 8 - 8 < 8) by omega, show 24 + b - 8 - 8 - 8 = b by omega]

private theorem pageMask_toNat4 (a : Addr) :
    (a &&& 0xfffffffffffff000#64).toNat = a.toNat / 4096 * 4096 := by
  rw [BitVec.toNat_and]
  change a.toNat &&& 0xfffffffffffff000 = _
  have hi := Nat.and_div_two_pow (a := a.toNat) (b := 0xfffffffffffff000) (n := 12)
  have lo := Nat.and_mod_two_pow (a := a.toNat) (b := 0xfffffffffffff000) (n := 12)
  have bound : a.toNat / 4096 < 2 ^ 52 := by have h := a.isLt; omega
  change (a.toNat &&& 0xfffffffffffff000) / 4096 = a.toNat / 4096 &&& (2 ^ 52 - 1) at hi
  rw [Nat.and_two_pow_sub_one_of_lt_two_pow bound] at hi
  change (a.toNat &&& 0xfffffffffffff000) % 4096 = a.toNat % 4096 &&& 0 at lo
  rw [Nat.and_zero] at lo
  omega

private theorem scalarDataRAM4_of_aligned (s : SailMachine) (a : Addr)
    (mask : s.regs.get? Register.mseccfg = some 0) (alignment : a.toNat % 4 = 0) :
    ScalarDataRAM s a 4 := by
  refine ⟨mask, ?_, ?_⟩
  · simp only [is_aligned_vaddr, Sail.BitVec.toNatInt]
    have ht : (Int.ofNat a.toNat).tmod (↑(4 : Nat) : Int) = Int.ofNat (a.toNat % 4) :=
      Int.ofNat_tmod a.toNat 4
    rw [ht, alignment]; rfl
  · have unshift : a + BitVec.ofNat 64 4 - 1 = a + BitVec.ofNat 64 3 := by
      rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
    have bound := a.isLt
    have page : a &&& 0xfffffffffffff000#64 = (a + BitVec.ofNat 64 4 - 1) &&& 0xfffffffffffff000#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [unshift, pageMask_toNat4, pageMask_toNat4, BitVec.toNat_add, BitVec.toNat_ofNat]
      have lower : (a.toNat % 4096) % 4 = 0 := by
        rw [Nat.mod_mod_of_dvd _ (by decide)]; exact alignment
      omega
    have sameWidth : Sail.BitVec.addInt a ↑(4 : Nat) = a + BitVec.ofNat 64 4 := by simp [Sail.BitVec.addInt]
    have minusOne (x : Addr) : Sail.BitVec.subInt x 1 = x - 1 := rfl
    have inPage : ((a &&& 0xfffffffffffff000#64) == ((a + BitVec.ofNat 64 4 - 1) &&& 0xfffffffffffff000#64)) = true :=
      beq_iff_eq.mpr page
    simp only [split_on_page_boundary, Functions.pagesize_bits, sameWidth, minusOne]
    have expectedMask : Sail.BitVec.updateSubrange (ones (n := 64)) ((12 - 1 : Int).toNat) 0 (zeros (n := 12)) = 0xfffffffffffff000#64 := rfl
    change (if (a &&& Sail.BitVec.updateSubrange (ones (n := 64)) ((12 - 1 : Int).toNat) 0 (zeros (n := 12))) ==
        ((a + BitVec.ofNat 64 4 - 1) &&& Sail.BitVec.updateSubrange (ones (n := 64)) ((12 - 1 : Int).toNat) 0 (zeros (n := 12)))
      then pure (↑(4 : Nat), 0) else _ : SailM (Int × Int)).run s = _
    rw [expectedMask, inPage]
    rfl

private theorem vmem_read_addr_4_RAM {canRead : Addr → Nat → Bool} (m : Lantern.Reference.Memory)
    (s : SailMachine) (a : Addr) (board : ScalarBoard s) (win : RAMWindow a 4)
    (aligned : a.toNat % 4 = 0)
    (agree : RAMAgrees canRead m s) (allowed : canReadSpan canRead a 4 = true) :
    (vmem_read_addr (.Virtaddr a) 4 (.Load .Data) false false false).run s =
      .ok (.Ok (read32Mem m a)) s := by
  have hStatus := board.status
  have hPriv := board.privilege
  have hMprv : _get_Mstatus_MPRV 0#64 = 0#1 := rfl
  have dataRAM := scalarDataRAM4_of_aligned s a board.security aligned
  have page := dataRAM.singlePage
  have halign := dataRAM.aligned
  have addr := translateAddr_bare s a (.Load .Data) (Or.inl rfl) board
  have ram := scalarPhysicalRAM s a 4 (.Load .Data) board win aligned (Or.inl rfl)
  have ordinary := (ordinary_mmio s a 4 board win).1
  have rd := mem_read_RAM m s a 4 (.Load .Data) (by decide) board ram ordinary agree allowed
  rw [readValue_four] at rd
  simp only [EStateM.run] at page addr rd
  simp [vmem_read_addr, translate_and_read_value, SailME.run, PreSailME.run, ExceptT.run,
    ExceptT.mk, ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM,
    MonadLiftT.monadLift, MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run,
    bind, EStateM.bind, pure, EStateM.pure, PreSail.readReg, get, MonadState.get,
    getThe, MonadStateOf.get, EStateM.get, effectivePrivilege, translationMode, Functions.not,
    show (Privilege.Machine == .Machine) = true from rfl,
    hStatus, hMprv, hPriv, page, halign, addr, rd, sys_misaligned_order_decreasing,
    bits_of_virtaddr, PreSail.sail_assert, LeanRV64D.sail_assert,
    Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', BitVec.zeroExtend]

private theorem execute_LOAD4_RAM {canRead : Addr → Nat → Bool} (m : SailMachine) (s : CPU)
    (base dst : Reg) (imm : BitVec 12) (board : ScalarBoard m) (regs : RegistersAgree m s)
    (agree : RAMAgrees canRead s.mem m) :
    let a := s.reg base + imm.signExtend 64
    RAMWindow a 4 → a.toNat % 4 = 0 → canReadSpan canRead a 4 = true →
    (executeSupported (.Make_instruction_L (.LOAD (imm, .Regidx base, .Regidx dst, false, 4)))).run m =
      .ok (.Retire_Success ()) (writeGpr m dst ((read32Mem s.mem a).signExtend 64)) := by
  intro a win aligned allowed
  have readBase := run_readGpr m s regs base
  have tf := transformDataAddress_bare m a (.Load .Data) (Or.inl rfl) board
  have vr := vmem_read_addr_4_RAM s.mem m a board win aligned agree allowed
  have wr := run_writeGpr m dst ((read32Mem s.mem a).signExtend 64)
  have hwidth : (4 : Int) ≤ ↑Functions.xlen_bytes := by decide
  simp only [EStateM.run] at readBase tf vr wr
  change (execute_LOAD imm (.Regidx base) (.Regidx dst) false 4).run m = _
  unfold execute_LOAD
  simp [SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.bindCont,
    ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift, MonadLift.monadLift,
    Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind, pure, EStateM.pure,
    PreSail.sail_assert, LeanRV64D.sail_assert, hwidth, sign_extend,
    Sail.BitVec.signExtend, get_transformed_data_addr, ext_data_get_addr, vmem_read,
    readBase, tf, vr, extend_value, wr, RETIRE_SUCCESS, a]

private theorem addInt_zero_local32 (x : Addr) : Sail.BitVec.addInt x 0 = x := by
  simp [Sail.BitVec.addInt]

private theorem setWidth_extractLsb_4 (v : BitVec 32) :
    BitVec.setWidth 32 (Sail.BitVec.extractLsb v 31 0) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, Nat.zero_add]

private theorem mem_write_ea_RAM4 (s : SailMachine) (a : Addr)
    (board : ScalarBoard s) (win : RAMWindow a 4) (aligned : a.toNat % 4 = 0) :
    (mem_write_ea (.Physaddr a) 4 (.Store .Data) .PBMT_PMA false false false).run s =
      .ok (.Ok ()) s := by
  have hStatus := board.status
  have hPriv := board.privilege
  have hMprv : _get_Mstatus_MPRV 0#64 = 0#1 := rfl
  have ram := scalarPhysicalRAM s a 4 (.Store .Data) board win aligned (Or.inr (Or.inl rfl))
  have pma := physicalRAM_pma s a 4 (.Store .Data) ram
  have pmp := ram.protection
  simp only [EStateM.run] at pma pmp
  simp [mem_write_ea, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind,
    ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
    MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
    pure, EStateM.pure, pma, pmp, Functions.split_misaligned, Functions.bits_of_physaddr,
    Functions.misaligned_order, sys_misaligned_order_decreasing, write_kind_of_flags,
    untilFuelM, untilFuelM.go, PreSail.sail_assert, LeanRV64D.sail_assert,
    addInt_zero_local32, show (Splittability.CannotSplit == .CannotSplit) = true from rfl,
    write_ram_ea, effectivePrivilege, PreSail.readReg, get, MonadState.get, getThe,
    MonadStateOf.get, EStateM.get, hStatus, hMprv, hPriv]

private theorem mem_write_value_RAM4 (s : SailMachine) (a : Addr) (v : BitVec 32)
    (board : ScalarBoard s) (win : RAMWindow a 4) (aligned : a.toNat % 4 = 0) :
    (mem_write_value (.Physaddr a) 4 v (.Store .Data) .PBMT_PMA false false false).run s =
      .ok (.Ok true) (putByteList s (storeBytes (n := 4) a v)) := by
  have hStatus := board.status
  have hPriv := board.privilege
  have hMprv : _get_Mstatus_MPRV 0#64 = 0#1 := rfl
  have ram := scalarPhysicalRAM s a 4 (.Store .Data) board win aligned (Or.inr (Or.inl rfl))
  have pma := physicalRAM_pma s a 4 (.Store .Data) ram
  have pmp := ram.protection
  have ordinary := (ordinary_mmio s a 4 board win).2
  have wr := write_ram_plain s a 4 v
  have hslice : Sail.BitVec.extractLsb v 31 0 = v := by
    simp [Sail.BitVec.extractLsb, BitVec.extractLsb]
  simp only [EStateM.run] at pma pmp ordinary wr
  simp [mem_write_value, mem_write_value_meta, mem_write_value_priv_meta, default_meta,
    checked_mem_write, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind,
    ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
    MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
    pure, EStateM.pure, effectivePrivilege, PreSail.readReg, get, MonadState.get, getThe,
    MonadStateOf.get, EStateM.get, hStatus, hMprv, hPriv, pma, pmp, ordinary, hslice, wr,
    Functions.split_misaligned, Functions.bits_of_physaddr, Functions.misaligned_order,
    sys_misaligned_order_decreasing, write_kind_of_flags, untilFuelM, untilFuelM.go,
    PreSail.sail_assert, LeanRV64D.sail_assert, addInt_zero_local32,
    show (Splittability.CannotSplit == .CannotSplit) = true from rfl]

private theorem vmem_write_addr_RAM4 (m : SailMachine) (a : Addr) (v : BitVec 32)
    (board : ScalarBoard m) (win : RAMWindow a 4) (aligned : a.toNat % 4 = 0) :
    (vmem_write_addr (.Virtaddr a) 4 v (.Store .Data) false false false).run m =
      .ok (.Ok true) (putByteList m (storeBytes (n := 4) a v)) := by
  have hStatus := board.status
  have hPriv := board.privilege
  have hMprv : _get_Mstatus_MPRV 0#64 = 0#1 := rfl
  have dataRAM := scalarDataRAM4_of_aligned m a board.security aligned
  have page := dataRAM.singlePage
  have halign := dataRAM.aligned
  have addr := translateAddr_bare m a (.Store .Data) (Or.inr (Or.inl rfl)) board
  have ea := mem_write_ea_RAM4 m a board win aligned
  have wr := mem_write_value_RAM4 m a v board win aligned
  have hslice : Sail.BitVec.extractLsb v 31 0 = v := by
    simp [Sail.BitVec.extractLsb, BitVec.extractLsb]
  simp only [EStateM.run] at page addr ea wr
  simp [vmem_write_addr, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind,
    ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
    MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
    pure, EStateM.pure, PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get,
    EStateM.get, effectivePrivilege, translationMode, Functions.not,
    show (Privilege.Machine == .Machine) = true from rfl,
    hStatus, hMprv, hPriv, page, halign, addr, ea, wr, sys_misaligned_order_decreasing,
    bits_of_virtaddr, is_store_conditional, PreSail.sail_assert,
    LeanRV64D.sail_assert, hslice]

private theorem execute_STORE4_RAM {canRead : Addr → Nat → Bool} (m : SailMachine) (s : CPU)
    (src base : Reg) (imm : BitVec 12) (board : ScalarBoard m) (regs : RegistersAgree m s)
    (agree : RAMAgrees canRead s.mem m) :
    let a := s.reg base + imm.signExtend 64
    let v := (s.reg src).setWidth 32
    RAMWindow a 4 → a.toNat % 4 = 0 →
    ∃ m', (executeSupported (.Make_instruction_S (.STORE (imm, .Regidx src, .Regidx base, 4)))).run m =
        .ok (.Retire_Success ()) m' ∧
      m'.regs = m.regs ∧
      RAMAgrees canRead (store32Mem s.mem a v) m' := by
  intro a v win aligned
  have readBase := run_readGpr m s regs base
  have readSrc := run_readGpr m s regs src
  have tf := transformDataAddress_bare m a (.Store .Data) (Or.inr rfl) board
  have vw := vmem_write_addr_RAM4 m a v board win aligned
  have hwidth : (4 : Int) ≤ ↑Functions.xlen_bytes := by decide
  have hslice : Sail.BitVec.extractLsb (s.reg src) 31 0 = v := by
    simp [Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.setWidth_eq_extractLsb', v]
  simp only [EStateM.run] at readBase readSrc tf vw
  refine ⟨putByteList m (storeBytes (n := 4) a v), ?_, putByteList_regs _ _,
    write32Mem_agrees s.mem m a v agree win.noWrap⟩
  change (execute_STORE imm (.Regidx src) (.Regidx base) 4).run m = _
  unfold execute_STORE
  simp [SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.bindCont,
    ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift, MonadLift.monadLift,
    Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind, pure, EStateM.pure,
    PreSail.sail_assert, LeanRV64D.sail_assert, hwidth, sign_extend,
    Sail.BitVec.signExtend, get_transformed_data_addr, ext_data_get_addr, vmem_write,
    readBase, readSrc, tf, vw, hslice, RETIRE_SUCCESS, a, v]

private theorem retire_store_4_expanded {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (agree : StateAgrees canRead m s) (board : ScalarBoard m)
    (bytes : Nat) (i : instruction) (src base : Reg) (imm : BitVec 12)
    (hexpand : (executeSupported i).run (setNextPC m (cpuAdvance s bytes).pc) =
      .ok (.ExecuteAs (.Make_instruction_S (.STORE (imm, .Regidx src, .Regidx base, 4))))
        (setNextPC m (cpuAdvance s bytes).pc))
    (win : RAMWindow (s.reg base + imm.signExtend 64) 4)
    (aligned : (s.reg base + imm.signExtend 64).toNat % 4 = 0) :
    let a := s.reg base + imm.signExtend 64
    let v := (s.reg src).setWidth 32
    ∃ m', (retireScalar bytes i).run m = .ok true m' ∧
      ScalarBoard m' ∧
      StateAgrees canRead m' { s with pc := (cpuAdvance s bytes).pc, mem := store32Mem s.mem a v } := by
  intro a v
  let pc := (cpuAdvance s bytes).pc
  let next := setNextPC m pc
  have boardNext := board.of_system (SystemRegistersAgree.setNextPC m pc)
  have regsNext := agree.regs.next pc
  have ramNext := agree.ram.of_mem_eq (after := next) rfl
  obtain ⟨written, hexec, hregs, hram'⟩ :=
    execute_STORE4_RAM next s src base imm boardNext regsNext ramNext win aligned
  refine ⟨setPC written pc, ?_, ?_, ⟨?_, ?_⟩⟩
  · dsimp only [next, pc] at hexec
    simp only [retireScalar, run_bind, run_get_arch_pc m s agree.regs, run_set_next_pc, ← cpuAdvance_pc]
    simp only [hexpand, run_bind, hexec, run_pure]
    dsimp only [pc]
    rw [run_tick_pc _ (cpuAdvance s bytes).pc (by rw [hregs]; exact lookup_setNextPC m _)]
  · exact (boardNext.of_regs_eq hregs).of_system (SystemRegistersAgree.setPC written pc)
  · exact ⟨((RegistersAgree.of_regs_eq regsNext hregs).setPC pc).pc,
      ((RegistersAgree.of_regs_eq regsNext hregs).setPC pc).gprs⟩
  · exact hram'.of_mem_eq rfl

/-! ### Contract Machine Setup -/


private theorem retire_load_8_expanded {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (agree : StateAgrees canRead m s) (board : ScalarBoard m)
    (bytes : Nat) (i : instruction) (base dst : Reg) (imm : BitVec 12)
    (win : RAMWindow (s.reg base + imm.signExtend 64) 8)
    (aligned : (s.reg base + imm.signExtend 64).toNat % 8 = 0)
    (allowed : canReadSpan canRead (s.reg base + imm.signExtend 64) 8 = true)
    (hexpand : (executeSupported i).run (setNextPC m (cpuAdvance s bytes).pc) =
      .ok (.ExecuteAs (.Make_instruction_L (.LOAD (imm, .Regidx base, .Regidx dst, false, 8))))
        (setNextPC m (cpuAdvance s bytes).pc)) :
    let a := s.reg base + imm.signExtend 64
    let v := read64Mem s.mem a
    ∃ m', (retireScalar bytes i).run m = .ok true m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuPut (cpuAdvance s bytes) dst v) := by
  intro a v
  let pc := (cpuAdvance s bytes).pc
  let next := setNextPC m pc
  have boardNext := board.of_system (SystemRegistersAgree.setNextPC m pc)
  have regsNext := agree.regs.next pc
  have ramNext := agree.ram.of_mem_eq (after := next) rfl
  have hexec := execute_LOAD8_RAM next s base dst imm boardNext regsNext ramNext win aligned allowed
  let written := writeGpr next dst v
  let m' := setPC written pc
  have hcpu : { cpuPut s dst v with pc := pc } = cpuPut (cpuAdvance s bytes) dst v := by
    unfold cpuPut writeRegCpu cpuAdvance; split <;> rfl
  refine ⟨m', ?_, ?_, ⟨?_, ?_⟩⟩
  · simp only [retireScalar, run_bind, run_get_arch_pc m s agree.regs, run_set_next_pc, ← cpuAdvance_pc]
    dsimp only [next, pc] at hexec
    simp only [hexpand, run_bind, hexec, run_pure]
    dsimp only [m', written, next, pc]
    rw [run_tick_pc _ (cpuAdvance s bytes).pc (by rw [lookup_writeGpr_nextPC, lookup_setNextPC])]
  · exact board.of_system (((SystemRegistersAgree.setNextPC m pc).trans
      (SystemRegistersAgree.writeGpr next dst v)).trans (SystemRegistersAgree.setPC written pc))
  · rw [← hcpu]; exact (RegistersAgree.put (agree.regs.next pc) dst v).setPC pc
  · rw [cpuPut_mem, cpuAdvance_mem]
    exact agree.ram.of_mem_eq (by dsimp only [m', written, next]; simp [setPC, writeGpr]; split <;> rfl)

private theorem retire_load_4_expanded {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (agree : StateAgrees canRead m s) (board : ScalarBoard m)
    (bytes : Nat) (i : instruction) (base dst : Reg) (imm : BitVec 12)
    (win : RAMWindow (s.reg base + imm.signExtend 64) 4)
    (aligned : (s.reg base + imm.signExtend 64).toNat % 4 = 0)
    (allowed : canReadSpan canRead (s.reg base + imm.signExtend 64) 4 = true)
    (hexpand : (executeSupported i).run (setNextPC m (cpuAdvance s bytes).pc) =
      .ok (.ExecuteAs (.Make_instruction_L (.LOAD (imm, .Regidx base, .Regidx dst, false, 4))))
        (setNextPC m (cpuAdvance s bytes).pc)) :
    let a := s.reg base + imm.signExtend 64
    let v := (read32Mem s.mem a).signExtend 64
    ∃ m', (retireScalar bytes i).run m = .ok true m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuPut (cpuAdvance s bytes) dst v) := by
  intro a v
  let pc := (cpuAdvance s bytes).pc
  let next := setNextPC m pc
  have boardNext := board.of_system (SystemRegistersAgree.setNextPC m pc)
  have regsNext := agree.regs.next pc
  have ramNext := agree.ram.of_mem_eq (after := next) rfl
  have hexec := execute_LOAD4_RAM next s base dst imm boardNext regsNext ramNext win aligned allowed
  let written := writeGpr next dst v
  let m' := setPC written pc
  have hcpu : { cpuPut s dst v with pc := pc } = cpuPut (cpuAdvance s bytes) dst v := by
    unfold cpuPut writeRegCpu cpuAdvance; split <;> rfl
  refine ⟨m', ?_, ?_, ⟨?_, ?_⟩⟩
  · simp only [retireScalar, run_bind, run_get_arch_pc m s agree.regs, run_set_next_pc, ← cpuAdvance_pc]
    dsimp only [next, pc] at hexec
    simp only [hexpand, run_bind, hexec, run_pure]
    dsimp only [m', written, next, pc]
    rw [run_tick_pc _ (cpuAdvance s bytes).pc (by rw [lookup_writeGpr_nextPC, lookup_setNextPC])]
  · exact board.of_system (((SystemRegistersAgree.setNextPC m pc).trans
      (SystemRegistersAgree.writeGpr next dst v)).trans (SystemRegistersAgree.setPC written pc))
  · rw [← hcpu]; exact (RegistersAgree.put (agree.regs.next pc) dst v).setPC pc
  · rw [cpuPut_mem, cpuAdvance_mem]
    exact agree.ram.of_mem_eq (by dsimp only [m', written, next]; simp [setPC, writeGpr]; split <;> rfl)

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
      StateAgrees canRead m' { s with pc := (cpuAdvance s bytes).pc, mem := store64Mem s.mem a v } := by
  intro a v
  let pc := (cpuAdvance s bytes).pc
  let next := setNextPC m pc
  have boardNext := board.of_system (SystemRegistersAgree.setNextPC m pc)
  have regsNext := agree.regs.next pc
  have ramNext := agree.ram.of_mem_eq (after := next) rfl
  obtain ⟨written, hexec, hregs, hram'⟩ :=
    execute_STORE8_RAM next s src base imm boardNext regsNext ramNext win aligned
  refine ⟨setPC written pc, ?_, ?_, ⟨?_, ?_⟩⟩
  · dsimp only [next, pc] at hexec
    simp only [retireScalar, run_bind, run_get_arch_pc m s agree.regs, run_set_next_pc, ← cpuAdvance_pc]
    simp only [hexpand, run_bind, hexec, run_pure]
    dsimp only [pc]
    rw [run_tick_pc _ (cpuAdvance s bytes).pc (by rw [hregs]; exact lookup_setNextPC m _)]
  · exact (boardNext.of_regs_eq hregs).of_system (SystemRegistersAgree.setPC written pc)
  · exact ⟨((RegistersAgree.of_regs_eq regsNext hregs).setPC pc).pc,
      ((RegistersAgree.of_regs_eq regsNext hregs).setPC pc).gprs⟩
  · exact hram'.of_mem_eq rfl

private theorem access0_of_mod2 {a : Addr} (h : a.toNat % 2 = 0) :
    Sail.BitVec.access a 0 = 0#1 := by
  have hb : a[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]; simp [h]
  exact congrArg BitVec.ofBool hb

private theorem mask_lsb_zero (v : Addr) (hv : v.toNat % 2 = 0) :
    Sail.BitVec.update v 0 0#1 = v := by
  have h0 : v[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]; simp [hv]
  apply BitVec.eq_of_getElem_eq
  intro i hi
  by_cases hne : i = 0
  · subst hne; simp [Sail.BitVec.update, Sail.BitVec.updateSubrange', h0]
  · have hmaskBit : (18446744073709551614#64)[i] = true := by revert hi hne; revert i; decide
    simp [Sail.BitVec.update, Sail.BitVec.updateSubrange', hmaskBit]

private theorem and_not_one_eq_self (v : Addr) (hv : v.toNat % 2 = 0) :
    v &&& (~~~1#64) = v := by
  have h0 : v[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]; simp [hv]
  apply BitVec.eq_of_getElem_eq
  intro i hi
  by_cases hne : i = 0
  · subst hne; simp [h0]
  · have hmaskBit : (18446744073709551614#64 : BitVec 64)[i] = true := by revert hi hne; revert i; decide
    simp [hmaskBit]

private theorem run_JALR_imm (m : SailMachine) (s : CPU) (h : RegistersAgree m s) (board : ScalarBoard m)
    (imm : BitVec 12) (x d : Reg) (link : Addr) (hlink : m.regs.get? .nextPC = some link)
    (ht2 : (s.reg x + imm.signExtend 64).toNat % 2 = 0) :
    (executeSupported (.Make_instruction_J (.JALR (imm, .Regidx x, .Regidx d)))).run m =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m (s.reg x + imm.signExtend 64)) d link) := by
  have hMask := mask_lsb_zero (s.reg x + imm.signExtend 64) ht2
  have hJump := run_jump_to m (s.reg x + imm.signExtend 64) board.bare (access0_of_mod2 ht2)
  have hcf := run_zicfilp_off m board.bare
  have hElp : (update_elp_state (.Regidx x)).run m = .ok () m := by simp [update_elp_state, hcf]
  change (execute_JALR imm (.Regidx x) (.Regidx d)).run m = _
  unfold execute_JALR
  simp [run_map, hElp, get_next_pc, sign_extend, Sail.BitVec.signExtend,
    run_readGpr _ _ h, run_readRegister _ hlink, hMask, hJump, run_writeGpr]

private theorem retire_jalr {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (agree : StateAgrees canRead m s) (board : ScalarBoard m)
    (imm : BitVec 12) (x d : Reg)
    (ht2 : (s.reg x + imm.signExtend 64).toNat % 2 = 0) :
    let target := s.reg x + imm.signExtend 64
    let link := (cpuAdvance s 4).pc
    ∃ m', (retireScalar 4 (.Make_instruction_J (.JALR (imm, .Regidx x, .Regidx d)))).run m =
        .ok true m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuPut { s with pc := target } d link) := by
  intro target link
  let next := setNextPC m link
  have boardNext := board.of_system (SystemRegistersAgree.setNextPC m link)
  have regsNext := agree.regs.next link
  have hexec := run_JALR_imm next s regsNext boardNext imm x d link (lookup_setNextPC m link) ht2
  let after := writeGpr (setNextPC next target) d link
  have hmem : (cpuPut { s with pc := target } d link).mem = s.mem := by
    unfold cpuPut writeRegCpu; split <;> rfl
  refine ⟨setPC after target, ?_, ?_, ⟨?_, ?_⟩⟩
  · simp only [retireScalar, run_bind, run_get_arch_pc m s agree.regs, run_set_next_pc, ← cpuAdvance_pc]
    dsimp only [next, link, target] at hexec ⊢
    simp only [hexec, run_bind, run_pure]
    dsimp only [after]
    rw [run_tick_pc (writeGpr (setNextPC (setNextPC m (cpuAdvance s 4).pc) (s.reg x + imm.signExtend 64)) d (cpuAdvance s 4).pc) (s.reg x + imm.signExtend 64) (by rw [lookup_writeGpr_nextPC, lookup_setNextPC])]
  · exact board.of_system (((SystemRegistersAgree.setNextPC m link).trans
      (SystemRegistersAgree.setNextPC next target)).trans
      ((SystemRegistersAgree.writeGpr (setNextPC next target) d link).trans
        (SystemRegistersAgree.setPC after target)))
  · have hregsAfter := (RegistersAgree.put ((agree.regs.next link).next target) d link).setPC target
    by_cases hd : d = 0#5 <;> simpa [cpuPut, writeRegCpu, hd, after] using hregsAfter
  · rw [hmem]; exact agree.ram.of_mem_eq (by dsimp only [after, next]; simp [setPC, writeGpr]; split <;> rfl)

private theorem exec_LUI_c (m : SailMachine) (imm : BitVec 6) (rd : Reg) :
    (executeSupported (.Make_instruction_U (.UTYPE (imm.signExtend 20, .Regidx rd, .LUI)))).run m =
      .ok (.Retire_Success ()) (writeGpr m rd ((imm.signExtend 20 +++ 0#12).signExtend 64)) := by
  simp [executeSupported, executeScalar, execute_UTYPE, sign_extend, Sail.BitVec.signExtend,
    RETIRE_SUCCESS, run_map, run_writeGpr]

/-! ## Section 4: `cpuStep`, `Event`, `SailWalk`, `fixEnv`, `machine` -/

def cpuStep (s : CPU) : instruction → CPU
  | .Make_instruction_C (.C_ADDI16SP imm) =>
      cpuPut (cpuAdvance s 2) 2#5 (s.reg 2#5 + (imm +++ 0#4).signExtend 64)
  | .Make_instruction_C (.C_SDSP (imm, .Regidx rs2)) =>
      { s with pc := (cpuAdvance s 2).pc,
               mem := store64Mem s.mem (s.reg 2#5 + (imm +++ 0#3).zeroExtend 64) (s.reg rs2) }
  | .Make_instruction_C (.C_LDSP (imm, .Regidx rd)) =>
      cpuPut (cpuAdvance s 2) rd (read64Mem s.mem (s.reg 2#5 + (imm +++ 0#3).zeroExtend 64))
  | .Make_instruction_C (.C_SWSP (imm, .Regidx rs2)) =>
      { s with pc := (cpuAdvance s 2).pc,
               mem := store32Mem s.mem (s.reg 2#5 + (imm +++ 0#2).zeroExtend 64) ((s.reg rs2).setWidth 32) }
  | .Make_instruction_C (.C_LWSP (imm, .Regidx rd)) =>
      cpuPut (cpuAdvance s 2) rd ((read32Mem s.mem (s.reg 2#5 + (imm +++ 0#2).zeroExtend 64)).signExtend 64)
  | .Make_instruction_C (.C_LUI (imm, .Regidx rd)) =>
      cpuPut (cpuAdvance s 2) rd ((imm.signExtend 20 +++ 0#12).signExtend 64)
  | .Make_instruction_C (.C_LI (imm, .Regidx rd)) =>
      cpuPut (cpuAdvance s 2) rd (imm.signExtend 64)
  | .Make_instruction_C (.C_ADDI (imm, .Regidx rsd)) =>
      cpuPut (cpuAdvance s 2) rsd (s.reg rsd + imm.signExtend 64)
  | .Make_instruction_C (.C_ADDI4SPN (rdc, nzimm)) =>
      let rd := match rdc with | .Cregidx c => BitVec.ofNat 5 (8 + c.toNat)
      cpuPut (cpuAdvance s 2) rd (s.reg 2#5 + (0#2 +++ (nzimm +++ 0#2)).zeroExtend 64)
  | .Make_instruction_C (.C_ADD (.Regidx rd, .Regidx rs2)) =>
      cpuPut (cpuAdvance s 2) rd (s.reg rd + s.reg rs2)
  | .Make_instruction_C (.C_MV (.Regidx rd, .Regidx rs2)) =>
      cpuPut (cpuAdvance s 2) rd (s.reg rs2)
  | .Make_instruction_C (.C_JR (.Regidx rs1)) =>
      { s with pc := s.reg rs1 }
  | .Make_instruction_L (.LOAD (imm, .Regidx rs1, .Regidx rd, false, 8)) =>
      cpuPut (cpuAdvance s 4) rd (read64Mem s.mem (s.reg rs1 + imm.signExtend 64))
  | .Make_instruction_L (.LOAD (imm, .Regidx rs1, .Regidx rd, false, 4)) =>
      cpuPut (cpuAdvance s 4) rd ((read32Mem s.mem (s.reg rs1 + imm.signExtend 64)).signExtend 64)
  | .Make_instruction_I (.ITYPE (imm, .Regidx rs1, .Regidx rd, .ADDI)) =>
      cpuPut (cpuAdvance s 4) rd (s.reg rs1 + imm.signExtend 64)
  | .Make_instruction_S (.SHIFTIOP (shamt, .Regidx rs1, .Regidx rd, .SRLI)) =>
      cpuPut (cpuAdvance s 4) rd (s.reg rs1 >>> shamt.toNat)
  | .Make_instruction_B (.BTYPE (imm, .Regidx rs2, .Regidx rs1, .BLTU)) =>
      if (s.reg rs1).toNat < (s.reg rs2).toNat then { s with pc := s.pc + imm.signExtend 64 }
      else cpuAdvance s 4
  | .Make_instruction_U (.UTYPE (imm, .Regidx rd, .LUI)) =>
      cpuPut (cpuAdvance s 4) rd ((imm ++ 0#12).signExtend 64)
  | .Make_instruction_U (.UTYPE (imm, .Regidx rd, .AUIPC)) =>
      cpuPut (cpuAdvance s 4) rd (s.pc + (imm ++ 0#12).signExtend 64)
  | .Make_instruction_J (.JALR (imm, .Regidx rs1, .Regidx rd)) =>
      cpuPut { s with pc := (s.reg rs1 + imm.signExtend 64) &&& (~~~1#64) } rd (cpuAdvance s 4).pc
  | _ => s

def instrAccesses (s : CPU) : instruction → List DataAccess
  | .Make_instruction_L (.LOAD (imm, .Regidx base, _, false, width)) =>
      [⟨false, s.reg base + imm.signExtend 64, width.toNat⟩]
  | .Make_instruction_C (.C_SDSP (imm, _)) =>
      [⟨true, s.reg 2#5 + (imm +++ 0#3).zeroExtend 64, 8⟩]
  | .Make_instruction_C (.C_LDSP (imm, _)) =>
      [⟨false, s.reg 2#5 + (imm +++ 0#3).zeroExtend 64, 8⟩]
  | .Make_instruction_C (.C_SWSP (imm, _)) =>
      [⟨true, s.reg 2#5 + (imm +++ 0#2).zeroExtend 64, 4⟩]
  | .Make_instruction_C (.C_LWSP (imm, _)) =>
      [⟨false, s.reg 2#5 + (imm +++ 0#2).zeroExtend 64, 4⟩]
  | _ => []

def isRetInst : instruction → Bool
  | .Make_instruction_C (.C_JR (.Regidx rs1)) => rs1 == 1#5
  | _ => false

def mkEvent (s : CPU) (inst : instruction) : Event :=
  { pc := s.pc
    sp := s.reg 2#5
    accesses := instrAccesses s inst
    target := match inst with
      | .Make_instruction_J (.JALR (imm, .Regidx rs1, _)) =>
          some ((s.reg rs1 + imm.signExtend 64) &&& (~~~1#64))
      | _ => none }

inductive SailWalk (layout : Layout) :
    SailMachine → CPU → SailMachine → CPU → List Event → Prop where
  | last {m m' : SailMachine} {s : CPU} {inst : instruction} :
      s.pc ≠ layout.mix →
      s.pc ≠ layout.short →
      stepScalar.run m = .ok (some inst) m' →
      isRetInst inst = true →
      StateAgrees ramWindowPred m' (cpuStep s inst) →
      SailWalk layout m s m' (cpuStep s inst) [mkEvent s inst]
  | step {m m' mf : SailMachine} {s sf : CPU} {inst : instruction} {evs : List Event} :
      s.pc ≠ layout.mix →
      s.pc ≠ layout.short →
      stepScalar.run m = .ok (some inst) m' →
      isRetInst inst = false →
      StateAgrees ramWindowPred m' (cpuStep s inst) →
      SailWalk layout m' (cpuStep s inst) mf sf evs →
      SailWalk layout m s mf sf (mkEvent s inst :: evs)
  | callMix {m mMix mf : SailMachine} {s sMix sf : CPU} {evsMix evsPost : List Event} :
      s.pc = layout.mix →
      Lantern.RISCV64.lantern_get_randao_mix.SailWalk ramWindowPred m s mMix sMix evsMix →
      SailWalk layout mMix sMix mf sf evsPost →
      SailWalk layout m s mf sf (evsMix ++ evsPost)
  | callSha {m mSha mf : SailMachine} {s sSha sf : CPU} {evsSha evsPost : List Event} :
      s.pc = layout.short →
      Lantern.RISCV64.lantern_sha256_short.SailWalk layout.shortSpan layout.short layout.crypto m s mSha sSha evsSha →
      SailWalk layout mSha sSha mf sf evsPost →
      SailWalk layout m s mf sf (evsSha ++ evsPost)

private theorem SailWalk.last' {layout : Layout} {m m' : SailMachine} {s s1 : CPU} {inst : instruction}
    (hne1 : s.pc ≠ layout.mix) (hne2 : s.pc ≠ layout.short)
    (hs : stepScalar.run m = .ok (some inst) m')
    (hr : isRetInst inst = true)
    (heq : s1 = cpuStep s inst)
    (hag : StateAgrees ramWindowPred m' s1) :
    SailWalk layout m s m' s1 [mkEvent s inst] :=
  heq ▸ SailWalk.last hne1 hne2 hs hr (heq ▸ hag)

private theorem SailWalk.step' {layout : Layout} {m m' mf : SailMachine} {s s1 sf : CPU} {inst : instruction} {evs : List Event}
    (hne1 : s.pc ≠ layout.mix) (hne2 : s.pc ≠ layout.short)
    (hs : stepScalar.run m = .ok (some inst) m')
    (hr : isRetInst inst = false)
    (heq : s1 = cpuStep s inst)
    (hag : StateAgrees ramWindowPred m' s1)
    (rest : SailWalk layout m' s1 mf sf evs) :
    SailWalk layout m s mf sf (mkEvent s inst :: evs) :=
  SailWalk.step hne1 hne2 hs hr (heq ▸ hag) (heq ▸ rest)

theorem SailWalk.unique {layout : Layout} (hmix_ne_sha : layout.mix ≠ layout.short)
    {m mf1 mf2 : SailMachine} {s sf1 sf2 : CPU} {evs1 evs2 : List Event}
    (w1 : SailWalk layout m s mf1 sf1 evs1)
    (w2 : SailWalk layout m s mf2 sf2 evs2) :
    mf1 = mf2 ∧ sf1 = sf2 ∧ evs1 = evs2 := by
  induction w1 generalizing mf2 sf2 evs2 with
  | last hne1m hne1s hs1 hr1 _ =>
    cases w2 with
    | last _ _ hs2 _ _ => rw [hs1] at hs2; cases hs2; exact ⟨rfl, rfl, rfl⟩
    | step _ _ hs2 hr2 _ _ => rw [hs1] at hs2; cases hs2; exact absurd hr1 (by rw [hr2]; decide)
    | callMix heq2 _ _ => exact absurd heq2 hne1m
    | callSha heq2 _ _ => exact absurd heq2 hne1s
  | step hne1m hne1s hs1 hr1 _ rest1 ih =>
    cases w2 with
    | last _ _ hs2 hr2 _ => rw [hs1] at hs2; cases hs2; exact absurd hr2 (by rw [hr1]; decide)
    | step _ _ hs2 _ _ rest2 =>
      rw [hs1] at hs2; cases hs2
      obtain ⟨h1, h2, h3⟩ := ih rest2
      exact ⟨h1, h2, by rw [h3]⟩
    | callMix heq2 _ _ => exact absurd heq2 hne1m
    | callSha heq2 _ _ => exact absurd heq2 hne1s
  | callMix heq1 wmix1 rest1 ih =>
    cases w2 with
    | last hne2m _ _ _ _ => exact absurd heq1 hne2m
    | step hne2m _ _ _ _ _ => exact absurd heq1 hne2m
    | callMix _ wmix2 rest2 =>
      obtain ⟨hm, hs, he⟩ := GenericSailWalk.unique wmix1 wmix2
      subst hm; subst hs; subst he
      obtain ⟨h1, h2, h3⟩ := ih rest2
      exact ⟨h1, h2, by rw [h3]⟩
    | callSha heq2 _ _ => exact absurd (heq1.symm.trans heq2) hmix_ne_sha
  | callSha heq1 wsha1 rest1 ih =>
    cases w2 with
    | last _ hne2s _ _ _ => exact absurd heq1 hne2s
    | step _ hne2s _ _ _ _ => exact absurd heq1 hne2s
    | callMix heq2 _ _ => exact absurd (heq2.symm.trans heq1) hmix_ne_sha
    | callSha _ wsha2 rest2 =>
      obtain ⟨hm, hs, he⟩ := Lantern.RISCV64.lantern_sha256_short.SailWalk.unique wsha1 wsha2
      subst hm; subst hs; subst he
      obtain ⟨h1, h2, h3⟩ := ih rest2
      exact ⟨h1, h2, by rw [h3]⟩

def fixEnv (e : SeedEnv) (p : Preset) : Prop :=
  Placement e.layout ∧
  e.calleeName = (fun a =>
    if a == e.layout.mix then "lantern_get_randao_mix"
    else if a == e.layout.short then "lantern_sha256_short"
    else if a == e.layout.crypto then "crypto_sha256"
    else "") ∧
  e.board = ScalarBoard e.sail ∧
  e.view = StateAgrees ramWindowPred e.sail e.cpu ∧
  e.placed = RAMWindow e.base e.textBytes ∧
  e.imageRead = CodeLoaded p e.layout e.cpu.mem ∧
  e.canRead = ramWindowPred ∧
  e.canWrite = ramWindowPred ∧
  e.execRun = SailWalk e.layout

def RunEnv (e : SeedEnv) (m : Lantern.Reference.Memory) (a : Args) : Prop :=
  fixEnv e a.preset ∧
  Admissible (argsList a) (spec.stackBound .riscv64 m a)
    (spec.readable m a) (spec.writable m a) e.toEnv m ∧
  spec.entry m a

def machine : Lantern.Contract.Machine Args where
  Env := SeedEnv
  Final := Final
  admissible := fun e m a => fixEnv e a.preset ∧
    Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e.toEnv m
  stack := fun e => stack e.toEnv
  exec := fun e => Exec e.toEnv
  returned := fun e => Returned e.toEnv
  samePublic := fun e f => SamePublic e.toEnv f.toEnv ∧ e.shortOffset = f.shortOffset

/-! ## Section 5: Address, Fetch, Alignment, Stack, and Step Helpers -/

private theorem cpuPut_reg_eq (s : CPU) {d : Reg} (hd : d ≠ 0#5) (v : Addr) :
    (cpuPut s d v).reg d = v := by
  rw [cpuPut_reg]
  split
  · next h0 => exact absurd h0 hd
  · split
    · rfl
    · next hne => exact absurd rfl hne

private theorem cpuPut_reg_ne (s : CPU) (d r : Reg) (hdr : r ≠ d) (v : Addr) :
    (cpuPut s d v).reg r = s.reg r := by
  rw [cpuPut_reg]
  by_cases hr0 : r = 0#5
  · subst hr0; simp [CPU.reg]
  · rw [ite_eq_right (show ¬(r = (0 : Reg)) from hr0), ite_eq_right hdr]

private theorem addr_toNat_eq {n : Nat} (hn : n < 2 ^ 64) : (addr n).toNat = n := by
  simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

private theorem pc_mod2_at {base : Addr} {off : Nat}
    (hplaced : RAMWindow base callerFetchSize) (_hbase8 : base.toNat % 2 = 0)
    (hoff : off < callerFetchSize) (hoff2 : off % 2 = 0) :
    (base + BitVec.ofNat 64 off).toNat % 2 = 0 := by
  have hno := hplaced.noWrap
  have hlt1 : off < 2 ^ 64 := by omega
  have hlt2 : base.toNat + off < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2]
  omega

private theorem win2_at {base : Addr} {off : Nat}
    (hplaced : RAMWindow base callerFetchSize) (hfit : off + 4 ≤ callerFetchSize) :
    RAMWindow (base + BitVec.ofNat 64 off) 2 :=
  hplaced.offset (k := off) (size := 2) (by omega)

private theorem win4_at {base : Addr} {off : Nat}
    (hplaced : RAMWindow base callerFetchSize) (hfit : off + 4 ≤ callerFetchSize) :
    RAMWindow (base + BitVec.ofNat 64 off) 4 :=
  hplaced.offset (k := off) (size := 4) (by omega)

private theorem rvc_fetch_pre {p : Preset} {l : Layout} {s : CPU} {off : Nat}
    (hplaced : RAMWindow l.caller callerFetchSize) (hbase8 : l.caller.toNat % 2 = 0)
    (hload : CodeLoaded p l s.mem)
    (hpc : s.pc = l.caller + BitVec.ofNat 64 off) (hfit : off + 2 ≤ codeSize) (hoff2 : off % 2 = 0)
    {hw : BitVec 16} (hhw : expectedHalfAt l p off = hw) (hrvc : isRVC hw = true) :
    s.pc.toNat % 2 = 0 ∧
    RAMWindow s.pc 2 ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4) ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan ramWindowPred s.pc 2 = true) ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan ramWindowPred s.pc 4 = true) ∧
    readValue s.mem s.pc 2 = hw ∧
    isRVC hw = true := by
  have hct : off + 4 ≤ callerFetchSize := by unfold codeSize seedCodeSize at hfit; unfold callerFetchSize seedFetchSize; omega
  rw [hpc]
  refine ⟨pc_mod2_at hplaced hbase8 (by omega) hoff2,
    win2_at hplaced hct,
    fun _ => win4_at hplaced hct,
    fun _ => canReadSpan_of_ramWindow _ 2 (win2_at hplaced hct),
    fun _ => canReadSpan_of_ramWindow _ 4 (win4_at hplaced hct),
    ?_, hrvc⟩
  simpa only [hhw] using readValue2_at hload hfit

private theorem base_fetch_pre {p : Preset} {l : Layout} {s : CPU} {off : Nat}
    (hplaced : RAMWindow l.caller callerFetchSize) (hbase8 : l.caller.toNat % 2 = 0)
    (hload : CodeLoaded p l s.mem)
    (hpc : s.pc = l.caller + BitVec.ofNat 64 off) (hfit : off + 4 ≤ codeSize) (hoff2 : off % 2 = 0)
    {w : BitVec 32} (hw : expectedWordAt l p off = w) (hrvc : isRVC (expectedHalfAt l p off) = false) :
    s.pc.toNat % 2 = 0 ∧
    RAMWindow s.pc 4 ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan ramWindowPred s.pc 4 = true) ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan ramWindowPred s.pc 2 = true) ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan ramWindowPred (s.pc + 2#64) 2 = true) ∧
    readValue s.mem s.pc 4 = w ∧
    isRVC (readValue s.mem s.pc 2) = false := by
  have hct : off + 4 ≤ callerFetchSize := by unfold codeSize seedCodeSize at hfit; unfold callerFetchSize seedFetchSize; omega
  rw [hpc]
  refine ⟨pc_mod2_at hplaced hbase8 (by omega) hoff2,
    win4_at hplaced hct,
    fun _ => canReadSpan_of_ramWindow _ 4 (win4_at hplaced hct),
    fun _ => canReadSpan_of_ramWindow _ 2 (win2_at hplaced hct),
    fun _ => canReadSpan_of_ramWindow _ 2 (by
      rw [BitVec.add_assoc, bv_ofNat_add]
      exact hplaced.offset (k := off + 2) (size := 2) (by omega)),
    ?_, ?_⟩
  · simpa only [hw] using readValue4_at hload hfit
  · rw [readValue2_of_word hload hfit]; exact hrvc

private theorem stack_ge_bound {sp0 : Addr}
    (hstk : 0x80000000 + stackBoundVal ≤ sp0.toNat ∧ sp0.toNat ≤ 0x100000000) :
    112 ≤ sp0.toNat ∧ (sp0 - 112#64).toNat = sp0.toNat - 112 := by
  unfold stackBoundVal at hstk
  have h1 : 112 ≤ sp0.toNat := by omega
  have h2 : (sp0 - 112#64).toNat = sp0.toNat - 112 := by
    rw [BitVec.toNat_sub_of_le h1]; rfl
  exact ⟨h1, h2⟩

private theorem stack_add_toNat {sp0 : Addr}
    (hstk : 0x80000000 + stackBoundVal ≤ sp0.toNat ∧ sp0.toNat ≤ 0x100000000)
    (off : Nat) (hoff : off ≤ 112) :
    (sp0 - 112#64 + BitVec.ofNat 64 off).toNat = sp0.toNat - 112 + off := by
  have hsp1 := stack_ge_bound hstk
  unfold stackBoundVal at hstk
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
    hsp1.2, Nat.mod_eq_of_lt (by omega)]

private theorem stack_win_of_sub {sp0 : Addr}
    (hstk : 0x80000000 + stackBoundVal ≤ sp0.toNat ∧ sp0.toNat ≤ 0x100000000)
    (off sz : Nat) (hfit : off + sz ≤ 112) :
    RAMWindow (sp0 - 112#64 + BitVec.ofNat 64 off) sz := by
  have hnat := stack_add_toNat hstk off (by omega)
  unfold stackBoundVal at hstk
  refine ⟨by rw [hnat]; omega, by rw [hnat]; omega⟩

private theorem stack_align8_of_sub {sp0 : Addr}
    (hstk : 0x80000000 + stackBoundVal ≤ sp0.toNat ∧ sp0.toNat ≤ 0x100000000)
    (hal : sp0.toNat % 16 = 0) (off : Nat) (hoff : off ≤ 112) (hoff8 : off % 8 = 0) :
    (sp0 - 112#64 + BitVec.ofNat 64 off).toNat % 8 = 0 := by
  rw [stack_add_toNat hstk off hoff]; omega

private theorem stack_align4_of_sub {sp0 : Addr}
    (hstk : 0x80000000 + stackBoundVal ≤ sp0.toNat ∧ sp0.toNat ≤ 0x100000000)
    (hal : sp0.toNat % 16 = 0) (off : Nat) (hoff : off ≤ 112) (hoff4 : off % 4 = 0) :
    (sp0 - 112#64 + BitVec.ofNat 64 off).toNat % 4 = 0 := by
  rw [stack_add_toNat hstk off hoff]; omega

private theorem step_rvc_gpr {p : Preset} {l : Layout} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : RAMWindow l.caller callerFetchSize) (hbase8 : l.caller.toNat % 2 = 0)
    (hload : CodeLoaded p l s.mem)
    (off : Nat) (hpc : s.pc = l.caller + BitVec.ofNat 64 off)
    (hfit : off + 2 ≤ codeSize) (hoff2 : off % 2 = 0)
    (hw : BitVec 16) (hhw : expectedHalfAt l p off = hw) (hrvc : isRVC hw = true)
    (inst : instruction)
    (hdec : (ext_decode_compressed hw).run m = .ok inst m)
    (expanded : instruction) (dst : Reg) (val : Addr)
    (hexpand : (executeSupported inst).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs expanded) (setNextPC m (cpuAdvance s 2).pc))
    (hexec : (executeSupported expanded).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m (cpuAdvance s 2).pc) dst val))
    (hstep : cpuStep s inst = cpuPut (cpuAdvance s 2) dst val) :
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s inst) := by
  obtain ⟨hmod2, win2, win4, map2, map4, hread, hr⟩ :=
    rvc_fetch_pre hplaced hbase8 hload hpc hfit hoff2 hhw hrvc
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr_expanded m s agree board 2 inst expanded dst val hexpand hexec
  exact ⟨m', stepScalar_rvc m m' s agree board hmod2 win2 win4 map2 map4 hw hread hr inst hdec hret,
    hb', hstep ▸ hag'⟩

private theorem step_base_gpr {p : Preset} {l : Layout} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : RAMWindow l.caller callerFetchSize) (hbase8 : l.caller.toNat % 2 = 0)
    (hload : CodeLoaded p l s.mem)
    (off : Nat) (hpc : s.pc = l.caller + BitVec.ofNat 64 off)
    (hfit : off + 4 ≤ codeSize) (hoff2 : off % 2 = 0)
    (w : BitVec 32) (hw : expectedWordAt l p off = w) (hnr : isRVC (expectedHalfAt l p off) = false)
    (inst : instruction)
    (hdec : (ext_decode w).run m = .ok inst m)
    (dst : Reg) (val : Addr)
    (hexec : (executeSupported inst).run (setNextPC m (cpuAdvance s 4).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m (cpuAdvance s 4).pc) dst val))
    (hstep : cpuStep s inst = cpuPut (cpuAdvance s 4) dst val) :
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s inst) := by
  obtain ⟨hmod2, win4, map4, map2a, map2b, hread, hnr'⟩ :=
    base_fetch_pre hplaced hbase8 hload hpc hfit hoff2 hw hnr
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr m s agree board 4 inst dst val hexec
  exact ⟨m', stepScalar_base m m' s agree board hmod2 win4 map4 map2a map2b w hread hnr' inst hdec hret,
    hb', hstep ▸ hag'⟩

private theorem imm_sdsp_eq (imm : BitVec 6) :
    ((0#3 : BitVec 3) +++ (imm +++ 0#3)).signExtend 64 = (imm +++ 0#3).zeroExtend 64 := by
  revert imm; decide

private theorem ze9 (x : BitVec 9) : (zero_extend x : BitVec 12) = 0#3 +++ x := by revert x; decide
private theorem ze8 (x : BitVec 8) : (zero_extend x : BitVec 12) = 0#4 +++ x := by revert x; decide

private theorem imm_swsp_eq (imm : BitVec 6) :
    ((0#4 : BitVec 4) +++ (imm +++ 0#2)).signExtend 64 = (imm +++ 0#2).zeroExtend 64 := by
  revert imm; decide

private theorem step_rvc_sdsp {p : Preset} {l : Layout} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : RAMWindow l.caller callerFetchSize) (hbase8 : l.caller.toNat % 2 = 0)
    (hload : CodeLoaded p l s.mem)
    (off : Nat) (hpc : s.pc = l.caller + BitVec.ofNat 64 off)
    (hfit : off + 2 ≤ codeSize) (hoff2 : off % 2 = 0)
    (hw : BitVec 16) (hhw : expectedHalfAt l p off = hw) (hrvc : isRVC hw = true)
    (imm : BitVec 6) (rs2 : Reg)
    (hdec : (ext_decode_compressed hw).run m = .ok (.Make_instruction_C (.C_SDSP (imm, .Regidx rs2))) m)
    (hwin : RAMWindow (s.reg 2#5 + (imm +++ 0#3).zeroExtend 64) 8)
    (hal : (s.reg 2#5 + (imm +++ 0#3).zeroExtend 64).toNat % 8 = 0) :
    let inst := instruction.Make_instruction_C (.C_SDSP (imm, .Regidx rs2))
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s inst) := by
  intro inst
  obtain ⟨hmod2, win2, win4, map2, map4, hread, hr⟩ :=
    rvc_fetch_pre hplaced hbase8 hload hpc hfit hoff2 hhw hrvc
  have himm : ((0#3 : BitVec 3) +++ (imm +++ 0#3)).signExtend 64 = (imm +++ 0#3).zeroExtend 64 := imm_sdsp_eq imm
  have hsp : sp = .Regidx 2#5 := congrArg regidx.Regidx (by decide)
  have hexp : (executeSupported inst).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs (.Make_instruction_S (.STORE ((0#3 +++ (imm +++ 0#3)), .Regidx rs2, .Regidx 2#5, 8))))
        (setNextPC m (cpuAdvance s 2).pc) := by
    simp only [inst, executeSupported, executeScalar, hsp, ze9]; rfl
  obtain ⟨m', hret, hb', hag'⟩ := retire_store_8_expanded m s agree board 2 inst rs2 2#5 (0#3 +++ (imm +++ 0#3))
    (by simpa only [himm] using hwin) (by simpa only [himm] using hal) hexp
  refine ⟨m', stepScalar_rvc m m' s agree board hmod2 win2 win4 map2 map4 hw hread hr inst hdec hret, hb', ?_⟩
  simpa only [cpuStep, himm] using hag'

private theorem step_rvc_ldsp {p : Preset} {l : Layout} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : RAMWindow l.caller callerFetchSize) (hbase8 : l.caller.toNat % 2 = 0)
    (hload : CodeLoaded p l s.mem)
    (off : Nat) (hpc : s.pc = l.caller + BitVec.ofNat 64 off)
    (hfit : off + 2 ≤ codeSize) (hoff2 : off % 2 = 0)
    (hw : BitVec 16) (hhw : expectedHalfAt l p off = hw) (hrvc : isRVC hw = true)
    (imm : BitVec 6) (rd : Reg)
    (hdec : (ext_decode_compressed hw).run m = .ok (.Make_instruction_C (.C_LDSP (imm, .Regidx rd))) m)
    (hwin : RAMWindow (s.reg 2#5 + (imm +++ 0#3).zeroExtend 64) 8)
    (hal : (s.reg 2#5 + (imm +++ 0#3).zeroExtend 64).toNat % 8 = 0) :
    let inst := instruction.Make_instruction_C (.C_LDSP (imm, .Regidx rd))
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s inst) := by
  intro inst
  obtain ⟨hmod2, win2, win4, map2, map4, hread, hr⟩ :=
    rvc_fetch_pre hplaced hbase8 hload hpc hfit hoff2 hhw hrvc
  have himm : ((0#3 : BitVec 3) +++ (imm +++ 0#3)).signExtend 64 = (imm +++ 0#3).zeroExtend 64 := imm_sdsp_eq imm
  have hsp : sp = .Regidx 2#5 := congrArg regidx.Regidx (by decide)
  have hexp : (executeSupported inst).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs (.Make_instruction_L (.LOAD ((0#3 +++ (imm +++ 0#3)), .Regidx 2#5, .Regidx rd, false, 8))))
        (setNextPC m (cpuAdvance s 2).pc) := by
    simp only [inst, executeSupported, executeScalar, hsp, ze9]; rfl
  have hwin' : RAMWindow (s.reg 2#5 + (0#3 +++ (imm +++ 0#3)).signExtend 64) 8 := by
    simpa only [himm] using hwin
  obtain ⟨m', hret, hb', hag'⟩ := retire_load_8_expanded m s agree board 2 inst 2#5 rd (0#3 +++ (imm +++ 0#3))
    hwin' (by simpa only [himm] using hal) (canReadSpan_of_ramWindow _ 8 hwin') hexp
  refine ⟨m', stepScalar_rvc m m' s agree board hmod2 win2 win4 map2 map4 hw hread hr inst hdec hret, hb', ?_⟩
  simpa only [cpuStep, himm] using hag'

private theorem step_rvc_swsp {p : Preset} {l : Layout} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : RAMWindow l.caller callerFetchSize) (hbase8 : l.caller.toNat % 2 = 0)
    (hload : CodeLoaded p l s.mem)
    (off : Nat) (hpc : s.pc = l.caller + BitVec.ofNat 64 off)
    (hfit : off + 2 ≤ codeSize) (hoff2 : off % 2 = 0)
    (hw : BitVec 16) (hhw : expectedHalfAt l p off = hw) (hrvc : isRVC hw = true)
    (imm : BitVec 6) (rs2 : Reg)
    (hdec : (ext_decode_compressed hw).run m = .ok (.Make_instruction_C (.C_SWSP (imm, .Regidx rs2))) m)
    (hwin : RAMWindow (s.reg 2#5 + (imm +++ 0#2).zeroExtend 64) 4)
    (hal : (s.reg 2#5 + (imm +++ 0#2).zeroExtend 64).toNat % 4 = 0) :
    let inst := instruction.Make_instruction_C (.C_SWSP (imm, .Regidx rs2))
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s inst) := by
  intro inst
  obtain ⟨hmod2, win2, win4, map2, map4, hread, hr⟩ :=
    rvc_fetch_pre hplaced hbase8 hload hpc hfit hoff2 hhw hrvc
  have himm : ((0#4 : BitVec 4) +++ (imm +++ 0#2)).signExtend 64 = (imm +++ 0#2).zeroExtend 64 := imm_swsp_eq imm
  have hsp : sp = .Regidx 2#5 := congrArg regidx.Regidx (by decide)
  have hexp : (executeSupported inst).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs (.Make_instruction_S (.STORE ((0#4 +++ (imm +++ 0#2)), .Regidx rs2, .Regidx 2#5, 4))))
        (setNextPC m (cpuAdvance s 2).pc) := by
    simp only [inst, executeSupported, executeScalar, hsp, ze8]; rfl
  obtain ⟨m', hret, hb', hag'⟩ := retire_store_4_expanded m s agree board 2 inst rs2 2#5 (0#4 +++ (imm +++ 0#2))
    hexp (by simpa only [himm] using hwin) (by simpa only [himm] using hal)
  refine ⟨m', stepScalar_rvc m m' s agree board hmod2 win2 win4 map2 map4 hw hread hr inst hdec hret, hb', ?_⟩
  simpa only [cpuStep, himm] using hag'

private theorem step_rvc_lwsp {p : Preset} {l : Layout} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : RAMWindow l.caller callerFetchSize) (hbase8 : l.caller.toNat % 2 = 0)
    (hload : CodeLoaded p l s.mem)
    (off : Nat) (hpc : s.pc = l.caller + BitVec.ofNat 64 off)
    (hfit : off + 2 ≤ codeSize) (hoff2 : off % 2 = 0)
    (hw : BitVec 16) (hhw : expectedHalfAt l p off = hw) (hrvc : isRVC hw = true)
    (imm : BitVec 6) (rd : Reg)
    (hdec : (ext_decode_compressed hw).run m = .ok (.Make_instruction_C (.C_LWSP (imm, .Regidx rd))) m)
    (hwin : RAMWindow (s.reg 2#5 + (imm +++ 0#2).zeroExtend 64) 4)
    (hal : (s.reg 2#5 + (imm +++ 0#2).zeroExtend 64).toNat % 4 = 0) :
    let inst := instruction.Make_instruction_C (.C_LWSP (imm, .Regidx rd))
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s inst) := by
  intro inst
  obtain ⟨hmod2, win2, win4, map2, map4, hread, hr⟩ :=
    rvc_fetch_pre hplaced hbase8 hload hpc hfit hoff2 hhw hrvc
  have himm : ((0#4 : BitVec 4) +++ (imm +++ 0#2)).signExtend 64 = (imm +++ 0#2).zeroExtend 64 := imm_swsp_eq imm
  have hsp : sp = .Regidx 2#5 := congrArg regidx.Regidx (by decide)
  have hexp : (executeSupported inst).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs (.Make_instruction_L (.LOAD ((0#4 +++ (imm +++ 0#2)), .Regidx 2#5, .Regidx rd, false, 4))))
        (setNextPC m (cpuAdvance s 2).pc) := by
    simp only [inst, executeSupported, executeScalar, hsp, ze8]; rfl
  have hwin' : RAMWindow (s.reg 2#5 + (0#4 +++ (imm +++ 0#2)).signExtend 64) 4 := by
    simpa only [himm] using hwin
  obtain ⟨m', hret, hb', hag'⟩ := retire_load_4_expanded m s agree board 2 inst 2#5 rd (0#4 +++ (imm +++ 0#2))
    hwin' (by simpa only [himm] using hal) (canReadSpan_of_ramWindow _ 4 hwin') hexp
  refine ⟨m', stepScalar_rvc m m' s agree board hmod2 win2 win4 map2 map4 hw hread hr inst hdec hret, hb', ?_⟩
  simpa only [cpuStep, himm] using hag'

private theorem step_jalr_at {p : Preset} {l : Layout} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : RAMWindow l.caller callerFetchSize) (hbase8 : l.caller.toNat % 2 = 0)
    (hload : CodeLoaded p l s.mem)
    (off : Nat) (hpc : s.pc = l.caller + BitVec.ofNat 64 off)
    (hfit : off + 4 ≤ codeSize) (hoff2 : off % 2 = 0)
    (w : BitVec 32) (hw : expectedWordAt l p off = w) (hnr : isRVC (expectedHalfAt l p off) = false)
    (imm : BitVec 12) (rs1 rd : Reg)
    (hdec : (ext_decode w).run m = .ok (.Make_instruction_J (.JALR (imm, .Regidx rs1, .Regidx rd))) m)
    (ht2 : (s.reg rs1 + imm.signExtend 64).toNat % 2 = 0) :
    let inst := instruction.Make_instruction_J (.JALR (imm, .Regidx rs1, .Regidx rd))
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s inst) := by
  intro inst
  obtain ⟨hmod2, win4, map4, map2a, map2b, hread, hnr'⟩ :=
    base_fetch_pre hplaced hbase8 hload hpc hfit hoff2 hw hnr
  obtain ⟨m', hret, hb', hag'⟩ := retire_jalr m s agree board imm rs1 rd ht2
  refine ⟨m', stepScalar_base m m' s agree board hmod2 win4 map4 map2a map2b w hread hnr' inst hdec hret, hb', ?_⟩
  dsimp only [inst, cpuStep]; rw [and_not_one_eq_self _ ht2]; exact hag'

private theorem step_i_0e {p : Preset} {l : Layout} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : RAMWindow l.caller callerFetchSize) (hbase8 : l.caller.toNat % 2 = 0)
    (hload : CodeLoaded p l s.mem) (hpc : s.pc = l.caller + 14#64) :
    ∃ m', stepScalar.run m = .ok (some i_0e) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s i_0e) := by
  have hw0e : expectedWordAt l p 14 = 0x04536f63#32 := linkedOverflowWord l p
  have hnr0e : isRVC (expectedHalfAt l p 14) = false := fullWidth hw0e rfl
  obtain ⟨hmod2, win4, map4, map2a, map2b, hread, hnr'⟩ :=
    base_fetch_pre hplaced hbase8 hload hpc (by decide) (by decide) hw0e hnr0e
  have ht2 : (s.pc + (94#13 : BitVec 13).signExtend 64).toNat % 2 = 0 := by
    rw [hpc, BitVec.add_assoc, show (14#64 + (94#13 : BitVec 13).signExtend 64 : Addr) = BitVec.ofNat 64 108 from by decide]
    exact pc_mod2_at hplaced hbase8 (by unfold callerFetchSize seedFetchSize; omega) (by decide)
  have hexec := exec_BLTU (setNextPC m (cpuAdvance s 4).pc) s (agree.regs.next _)
    (board.of_system (SystemRegistersAgree.setNextPC m _)).bare 94#13 5#5 6#5 (access0_of_mod2 ht2)
  have hexec' : (executeSupported i_0e).run (setNextPC m (cpuAdvance s 4).pc) =
      .ok (.Retire_Success ())
        (if decide ((s.reg 6#5).toNat < (s.reg 5#5).toNat) then
           setNextPC (setNextPC m (cpuAdvance s 4).pc) (s.pc + (94#13 : BitVec 13).signExtend 64)
         else setNextPC m (cpuAdvance s 4).pc) := by
    simpa [i_0e] using hexec
  obtain ⟨m', hret, hb', hag'⟩ := retire_branch m s agree board 4 i_0e
    (decide ((s.reg 6#5).toNat < (s.reg 5#5).toNat)) (s.pc + (94#13 : BitVec 13).signExtend 64) hexec'
  refine ⟨m', stepScalar_base m m' s agree board hmod2 win4 map4 map2a map2b _ hread hnr' i_0e
    (dec32_0e m board.privilege board.security) hret, hb', ?_⟩
  by_cases hlt : (s.reg 6#5).toNat < (s.reg 5#5).toNat
  · simpa only [cpuStep, hlt, decide_true, ite_true] using hag'
  · simpa only [cpuStep, cpuAdvance, hlt, decide_false, Bool.false_eq_true, ite_false] using hag'

private theorem step_i_64 {p : Preset} {l : Layout} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : RAMWindow l.caller callerFetchSize) (hbase8 : l.caller.toNat % 2 = 0)
    (hload : CodeLoaded p l s.mem)
    (off : Nat) (hpc : s.pc = l.caller + BitVec.ofNat 64 off) (hfit : off + 2 ≤ codeSize) (hoff2 : off % 2 = 0)
    (hhw : expectedHalfAt l p off = 0x8082#16)
    (hra2 : (s.reg 1#5).toNat % 2 = 0) :
    ∃ m', stepScalar.run m = .ok (some i_64) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s i_64) := by
  obtain ⟨hmod2, win2, win4, map2, map4, hread, hr⟩ :=
    rvc_fetch_pre hplaced hbase8 hload hpc hfit hoff2 hhw (by decide)
  have hexec := run_JALR_zero (setNextPC m (cpuAdvance s 2).pc) s (agree.regs.next _)
    (board.of_system (SystemRegistersAgree.setNextPC m _)) 1#5 0#5 (cpuAdvance s 2).pc
    (lookup_setNextPC m _) hra2
  obtain ⟨m', hret, hb', hag'⟩ := retire_jump_expanded m s agree board 2 i_64
    (.Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5))) (s.reg 1#5) rfl
    (by simpa only [show (0#12 : BitVec 12) = 0#12 from rfl] using hexec)
  exact ⟨m', stepScalar_rvc m m' s agree board hmod2 win2 win4 map2 map4 _ hread hr i_64
    (dec16_part2 m board.misa).2.2.2.2.1 hret, hb', hag'⟩

/-! ## Public Filter & Preserved Register Helpers -/

private def pubFilter (e : Env) (p : Lantern.Reference.Address) : Bool :=
  !decide (stack e p) && !decide (image e p)

private theorem pubFilter_eq {e₁ e₂ : Env} (hpub : SamePublic e₁ e₂) :
    pubFilter e₁ = pubFilter e₂ := by
  funext p
  simp only [pubFilter]
  have hr2 : e₁.cpu.reg 2#5 = e₂.cpu.reg 2#5 := hpub.2.2.2.2.2.2.1
  have hs : stack e₁ p ↔ stack e₂ p := by
    simp [stack, hpub.2.2.2.1, hr2]
  have hi : image e₁ p ↔ image e₂ p := by
    simp [image, hpub.1, hpub.2.1]
  simp only [decide_eq_decide.mpr hs, decide_eq_decide.mpr hi]

private theorem lp64d_preserved_ne {r : Nat} (hr : r ∈ lp64dPreservedRegs) (hr2 : r ≠ 2) :
    BitVec.ofNat 5 r ≠ 0#5 ∧ BitVec.ofNat 5 r ≠ 1#5 ∧ BitVec.ofNat 5 r ≠ 2#5 ∧
    BitVec.ofNat 5 r ≠ 5#5 ∧ BitVec.ofNat 5 r ≠ 6#5 ∧ BitVec.ofNat 5 r ≠ 10#5 ∧
    BitVec.ofNat 5 r ≠ 11#5 ∧ BitVec.ofNat 5 r ≠ 12#5 ∧ BitVec.ofNat 5 r ≠ 13#5 := by
  simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro h; have ht := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at ht; omega)

private theorem store64Mem_outside_stack {e : SeedEnv}
    {mem : Lantern.Reference.Memory}
    (hBound : e.bound = stackBoundVal)
    (hstk : 0x80000000 + stackBoundVal ≤ (e.cpu.reg 2#5).toNat ∧ (e.cpu.reg 2#5).toNat ≤ 0x100000000)
    (off : Nat) (hoff : off + 8 ≤ 112) (val : Addr)
    (q : Addr) (hnst : ¬stack e q) :
    store64Mem mem (e.cpu.reg 2#5 - 112#64 + BitVec.ofNat 64 off) val q = mem q := by
  let target := e.cpu.reg 2#5 - 112#64 + BitVec.ofNat 64 off
  have hsp1 := stack_ge_bound hstk
  have htarget_nat : target.toNat = (e.cpu.reg 2#5).toNat - 112 + off := by
    dsimp only [target]; unfold stackBoundVal at hstk
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64), hsp1.2,
      Nat.mod_eq_of_lt (by omega)]
  have hfit_t : Fits target.toNat 8 := by unfold Fits; unfold stackBoundVal at hstk; omega
  have hnw : ¬Within target.toNat 8 q := by
    intro hw; apply hnst; unfold stack; rw [hBound, show (2 : Reg) = 2#5 from rfl]
    unfold Within at hw; unfold stackBoundVal at *; omega
  have haddr_t : addr target.toNat = target := by
    apply BitVec.eq_of_toNat_eq; unfold addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt target.isLt]
  change store64Mem mem target val q = mem q
  rw [← haddr_t, store64Mem_outside mem target.toNat val hfit_t q hnw]

private theorem store32Mem_outside_stack {e : SeedEnv}
    {mem : Lantern.Reference.Memory}
    (hBound : e.bound = stackBoundVal)
    (hstk : 0x80000000 + stackBoundVal ≤ (e.cpu.reg 2#5).toNat ∧ (e.cpu.reg 2#5).toNat ≤ 0x100000000)
    (off : Nat) (hoff : off + 4 ≤ 112) (val : BitVec 32)
    (q : Addr) (hnst : ¬stack e q) :
    store32Mem mem (e.cpu.reg 2#5 - 112#64 + BitVec.ofNat 64 off) val q = mem q := by
  let target := e.cpu.reg 2#5 - 112#64 + BitVec.ofNat 64 off
  have hsp1 := stack_ge_bound hstk
  have htarget_nat : target.toNat = (e.cpu.reg 2#5).toNat - 112 + off := by
    dsimp only [target]; unfold stackBoundVal at hstk
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64), hsp1.2,
      Nat.mod_eq_of_lt (by omega)]
  have hfit_t : Fits target.toNat 4 := by unfold Fits; unfold stackBoundVal at hstk; omega
  have hnw : ¬Within target.toNat 4 q := by
    intro hw; apply hnst; unfold stack; rw [hBound, show (2 : Reg) = 2#5 from rfl]
    unfold Within at hw; unfold stackBoundVal at *; omega
  have haddr_t : addr target.toNat = target := by
    apply BitVec.eq_of_toNat_eq; unfold addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt target.isLt]
  change store32Mem mem target val q = mem q
  rw [← haddr_t, store32Mem_outside mem target.toNat val hfit_t q hnw]

private theorem codeLoaded_store64_stack {p : Preset} {e : SeedEnv}
    {m : Lantern.Reference.Memory} {a : Args} {mem : Lantern.Reference.Memory}
    (hLayout : Placement e.layout)
    (hBound : e.bound = stackBoundVal)
    (hStackApart : ∀ q, stack e q → ¬image e q ∧ ¬spec.readable m a q ∧ ¬spec.writable m a q)
    (hMemPl : CodeLoaded p e.layout mem)
    (hstk : 0x80000000 + stackBoundVal ≤ (e.cpu.reg 2#5).toNat ∧ (e.cpu.reg 2#5).toNat ≤ 0x100000000)
    (off : Nat) (hoff : off + 8 ≤ 112) (val : Addr) :
    CodeLoaded p e.layout (store64Mem mem (e.cpu.reg 2#5 - 112#64 + BitVec.ofNat 64 off) val) := by
  apply hMemPl.of_image_eq hLayout
  intro q himg
  exact store64Mem_outside_stack hBound hstk off hoff val q
    (fun hst => (hStackApart q hst).1 himg)

private theorem codeLoaded_store32_stack {p : Preset} {e : SeedEnv}
    {m : Lantern.Reference.Memory} {a : Args} {mem : Lantern.Reference.Memory}
    (hLayout : Placement e.layout)
    (hBound : e.bound = stackBoundVal)
    (hStackApart : ∀ q, stack e q → ¬image e q ∧ ¬spec.readable m a q ∧ ¬spec.writable m a q)
    (hMemPl : CodeLoaded p e.layout mem)
    (hstk : 0x80000000 + stackBoundVal ≤ (e.cpu.reg 2#5).toNat ∧ (e.cpu.reg 2#5).toNat ≤ 0x100000000)
    (off : Nat) (hoff : off + 4 ≤ 112) (val : BitVec 32) :
    CodeLoaded p e.layout (store32Mem mem (e.cpu.reg 2#5 - 112#64 + BitVec.ofNat 64 off) val) := by
  apply hMemPl.of_image_eq hLayout
  intro q himg
  exact store32Mem_outside_stack hBound hstk off hoff val q
    (fun hst => (hStackApart q hst).1 himg)

private theorem ramWindow_4_of_pointwise (a : Nat) (hfit : Fits a 4)
    (hall : ∀ j < 4, ramWindowPred (addr a + BitVec.ofNat 64 j) 1 = true) :
    RAMWindow (addr a) 4 := by
  have h0 := hall 0 (by omega)
  have h3 := hall 3 (by omega)
  unfold ramWindowPred at h0 h3
  rw [decide_eq_true_eq] at h0 h3
  rw [BitVec.add_zero] at h0
  have ha3 : (addr a + BitVec.ofNat 64 3).toNat = (addr a).toNat + 3 := by
    rw [addr_add_nat a 3 (by unfold Fits at hfit; omega)]
    unfold Fits at hfit
    simp only [addr, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : a + 3 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : a < 2 ^ 64)]
  have h32 := h3.2
  rw [ha3] at h32
  exact ⟨h0.1, by omega⟩

private theorem ramWindow_8_of_pointwise (a : Nat) (hfit : Fits a 8)
    (hall : ∀ j < 8, ramWindowPred (addr a + BitVec.ofNat 64 j) 1 = true) :
    RAMWindow (addr a) 8 := by
  have h0 := hall 0 (by omega)
  have h7 := hall 7 (by omega)
  unfold ramWindowPred at h0 h7
  rw [decide_eq_true_eq] at h0 h7
  rw [BitVec.add_zero] at h0
  have ha7 : (addr a + BitVec.ofNat 64 7).toNat = (addr a).toNat + 7 := by
    rw [addr_add_nat a 7 (by unfold Fits at hfit; omega)]
    unfold Fits at hfit
    simp only [addr, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : a + 7 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : a < 2 ^ 64)]
  have h72 := h7.2
  rw [ha7] at h72
  exact ⟨h0.1, by omega⟩


private theorem read64Mem_bytes (mem : Lantern.Reference.Memory) (a : Addr) :
    read64Mem mem a =
      (((((((mem (a + 7#64)).append (mem (a + 6#64))).append (mem (a + 5#64))).append
        (mem (a + 4#64))).append (mem (a + 3#64))).append (mem (a + 2#64))).append
        (mem (a + 1#64))).append (mem a) := rfl

private theorem read64Mem_congr_bytes (m1 m2 : Lantern.Reference.Memory) (a : Addr)
    (h : ∀ j < 8, m1 (a + BitVec.ofNat 64 j) = m2 (a + BitVec.ofNat 64 j)) :
    read64Mem m1 a = read64Mem m2 a := by
  have b0 := h 0 (by omega); simp only [BitVec.add_zero] at b0
  have b1 : m1 (a + 1#64) = m2 (a + 1#64) := h 1 (by omega)
  have b2 : m1 (a + 2#64) = m2 (a + 2#64) := h 2 (by omega)
  have b3 : m1 (a + 3#64) = m2 (a + 3#64) := h 3 (by omega)
  have b4 : m1 (a + 4#64) = m2 (a + 4#64) := h 4 (by omega)
  have b5 : m1 (a + 5#64) = m2 (a + 5#64) := h 5 (by omega)
  have b6 : m1 (a + 6#64) = m2 (a + 6#64) := h 6 (by omega)
  have b7 : m1 (a + 7#64) = m2 (a + 7#64) := h 7 (by omega)
  simp only [read64Mem, b0, b1, b2, b3, b4, b5, b6, b7]

private theorem read64Mem_store64Mem_same (mem : Lantern.Reference.Memory) (a : Nat) (v : Addr)
    (hfit : Fits a 8) :
    read64Mem (store64Mem mem (addr a) v) (addr a) = v := by
  rw [read64Mem_eq_ofNat_u64At _ a hfit, u64At_store64Mem mem a v hfit,
    BitVec.ofNat_toNat, BitVec.setWidth_eq]

private theorem read64Mem_store64Mem_disjoint (mem : Lantern.Reference.Memory) (base : Addr)
    (off1 off2 : Nat) (h1 : off1 + 8 ≤ 112) (h2 : off2 + 8 ≤ 112)
    (hdisj : off1 + 8 ≤ off2 ∨ off2 + 8 ≤ off1) (hle : 112 ≤ base.toNat)
    (hhi : base.toNat ≤ 0x100000000) (v : Addr) :
    read64Mem (store64Mem mem (base - 112#64 + BitVec.ofNat 64 off1) v)
      (base - 112#64 + BitVec.ofNat 64 off2) =
    read64Mem mem (base - 112#64 + BitVec.ofNat 64 off2) := by
  let a1 := base - 112#64 + BitVec.ofNat 64 off1
  let a2 := base - 112#64 + BitVec.ofNat 64 off2
  have hb_sub : (base - 112#64).toNat = base.toNat - 112 := by
    rw [BitVec.toNat_sub_of_le hle]; rfl
  have ha1 : a1.toNat = base.toNat - 112 + off1 := by
    dsimp only [a1]; rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off1 < 2 ^ 64),
      hb_sub, Nat.mod_eq_of_lt (by omega)]
  have ha2 : a2.toNat = base.toNat - 112 + off2 := by
    dsimp only [a2]; rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off2 < 2 ^ 64),
      hb_sub, Nat.mod_eq_of_lt (by omega)]
  have hfit1 : Fits a1.toNat 8 := by unfold Fits; omega
  have ha1_eq : addr a1.toNat = a1 := by
    apply BitVec.eq_of_toNat_eq; unfold addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt a1.isLt]
  apply read64Mem_congr_bytes
  intro j hj
  have hnw : ¬Within a1.toNat 8 (a2 + BitVec.ofNat 64 j) := by
    unfold Within
    rw [ha1, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
      ha2, Nat.mod_eq_of_lt (by omega)]
    omega
  change store64Mem mem a1 v (a2 + BitVec.ofNat 64 j) = mem (a2 + BitVec.ofNat 64 j)
  rw [← ha1_eq]; exact store64Mem_outside mem a1.toNat v hfit1 _ hnw

private theorem read64Mem_store32Mem_disjoint (mem : Lantern.Reference.Memory) (base : Addr)
    (off1 off2 : Nat) (h1 : off1 + 4 ≤ 112) (h2 : off2 + 8 ≤ 112)
    (hdisj : off1 + 4 ≤ off2 ∨ off2 + 8 ≤ off1) (hle : 112 ≤ base.toNat)
    (hhi : base.toNat ≤ 0x100000000) (v : BitVec 32) :
    read64Mem (store32Mem mem (base - 112#64 + BitVec.ofNat 64 off1) v)
      (base - 112#64 + BitVec.ofNat 64 off2) =
    read64Mem mem (base - 112#64 + BitVec.ofNat 64 off2) := by
  let a1 := base - 112#64 + BitVec.ofNat 64 off1
  let a2 := base - 112#64 + BitVec.ofNat 64 off2
  have hb_sub : (base - 112#64).toNat = base.toNat - 112 := by
    rw [BitVec.toNat_sub_of_le hle]; rfl
  have ha1 : a1.toNat = base.toNat - 112 + off1 := by
    dsimp only [a1]; rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off1 < 2 ^ 64),
      hb_sub, Nat.mod_eq_of_lt (by omega)]
  have ha2 : a2.toNat = base.toNat - 112 + off2 := by
    dsimp only [a2]; rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off2 < 2 ^ 64),
      hb_sub, Nat.mod_eq_of_lt (by omega)]
  have hfit1 : Fits a1.toNat 4 := by unfold Fits; omega
  have ha1_eq : addr a1.toNat = a1 := by
    apply BitVec.eq_of_toNat_eq; unfold addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt a1.isLt]
  apply read64Mem_congr_bytes
  intro j hj
  have hnw : ¬Within a1.toNat 4 (a2 + BitVec.ofNat 64 j) := by
    unfold Within
    rw [ha1, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
      ha2, Nat.mod_eq_of_lt (by omega)]
    omega
  change store32Mem mem a1 v (a2 + BitVec.ofNat 64 j) = mem (a2 + BitVec.ofNat 64 j)
  rw [← ha1_eq]; exact store32Mem_outside mem a1.toNat v hfit1 _ hnw

private theorem store32Mem_outside_stack_off (mem : Lantern.Reference.Memory) (base : Addr)
    (off1 off2 : Nat) (h1 : off1 + 4 ≤ 112) (h2 : off2 < 112)
    (hne : off2 < off1 ∨ off1 + 4 ≤ off2) (hle : 112 ≤ base.toNat)
    (hhi : base.toNat ≤ 0x100000000) (v : BitVec 32) :
    store32Mem mem (base - 112#64 + BitVec.ofNat 64 off1) v (base - 112#64 + BitVec.ofNat 64 off2) =
      mem (base - 112#64 + BitVec.ofNat 64 off2) := by
  let a1 := base - 112#64 + BitVec.ofNat 64 off1
  let a2 := base - 112#64 + BitVec.ofNat 64 off2
  have hb_sub : (base - 112#64).toNat = base.toNat - 112 := by
    rw [BitVec.toNat_sub_of_le hle]; rfl
  have ha1 : a1.toNat = base.toNat - 112 + off1 := by
    dsimp only [a1]; rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off1 < 2 ^ 64),
      hb_sub, Nat.mod_eq_of_lt (by omega)]
  have ha2 : a2.toNat = base.toNat - 112 + off2 := by
    dsimp only [a2]; rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off2 < 2 ^ 64),
      hb_sub, Nat.mod_eq_of_lt (by omega)]
  have hfit1 : Fits a1.toNat 4 := by unfold Fits; omega
  have ha1_eq : addr a1.toNat = a1 := by
    apply BitVec.eq_of_toNat_eq; unfold addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt a1.isLt]
  have hnw : ¬Within a1.toNat 4 a2 := by
    unfold Within; rw [ha1, ha2]; omega
  change store32Mem mem a1 v a2 = mem a2
  rw [← ha1_eq]; exact store32Mem_outside mem a1.toNat v hfit1 a2 hnw

/-! ### Prefix (`0x00..0x0e`) -/

def prefixEvents (_ : Preset) (base sp0 aEpoch : Addr) : List Event :=
  let sp1 := sp0 - 112#64
  [ { pc := base, sp := sp0, accesses := [], target := none }
  , { pc := base + 2#64, sp := sp1, accesses := [⟨true, sp1 + 96#64, 8⟩], target := none }
  , { pc := base + 4#64, sp := sp1, accesses := [⟨false, aEpoch, 8⟩], target := none }
  , { pc := base + 8#64, sp := sp1, accesses := [], target := none }
  , { pc := base + 12#64, sp := sp1, accesses := [], target := none }
  , { pc := base + 14#64, sp := sp1, accesses := [], target := none } ]

private structure PrefixPost (e : SeedEnv)
    (m : Lantern.Reference.Memory) (a : Args) (s : CPU) (subtracted : Bool := false) : Prop where
  pc : s.pc = e.layout.caller + if u64At m a.epoch + epochsPerHistoricalVector a.preset ≥ 2 ^ 64 then 0x6c#64 else
    if subtracted then 0x14#64 else 0x12#64
  ra : s.reg 1#5 = e.cpu.reg 1#5
  sp : s.reg 2#5 = e.cpu.reg 2#5 - 112#64
  t0 : s.reg 5#5 = BitVec.ofNat 64 (u64At m a.epoch)
  t1 : s.reg 6#5 = BitVec.ofNat 64 (u64At m a.epoch +
    if subtracted then seedLookaheadOffset a.preset else epochsPerHistoricalVector a.preset)
  a0 : s.reg 10#5 = addr a.state
  a1 : s.reg 11#5 = addr a.epoch
  a2 : s.reg 12#5 = addr a.domain_type
  a3 : s.reg 13#5 = addr a.out
  rest14_17 : ∀ r ∈ ([14, 15, 16, 17] : List Nat), s.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)
  pres : ∀ r ∈ lp64dPreservedRegs, s.reg (BitVec.ofNat 5 r) =
    if r = 2 then e.cpu.reg 2#5 - 112#64 else e.cpu.reg (BitVec.ofNat 5 r)
  loaded : CodeLoaded a.preset e.layout s.mem
  slotRa : read64Mem s.mem (e.cpu.reg 2#5 - 112#64 + 96#64) = e.cpu.reg 1#5
  outside : ∀ q, ¬stack e q → s.mem q = m q

private theorem run_prefix {e : SeedEnv}
    {m : Lantern.Reference.Memory} {a : Args} (hr : RunEnv e m a) :
    ∃ mp sp_p, ScalarBoard mp ∧ StateAgrees ramWindowPred mp sp_p ∧
      PrefixPost e m a sp_p ∧
      (∀ mf f tailEvs,
        SailWalk e.layout mp sp_p mf f tailEvs →
        SailWalk e.layout e.sail e.cpu mf f
          (prefixEvents a.preset e.layout.caller (e.cpu.reg 2#5) (addr a.epoch) ++ tailEvs)) := by
  obtain ⟨hfix, hadm, hent⟩ := hr
  rcases hfix with ⟨hLayout, _, hBoardEq, hViewEq, hPlacedEq, hImgEq,
    hcrEq, hcwEq, _⟩
  have hbase8 := hLayout.callerAligned
  have hcaller := hLayout.callerRAM
  have hb0 : ScalarBoard e.sail := hBoardEq ▸ hadm.board
  have hag0 : StateAgrees ramWindowPred e.sail e.cpu := hViewEq ▸ hadm.view
  have hplaced0 : RAMWindow e.base e.textBytes := hPlacedEq ▸ hadm.placed
  have hload0 : CodeLoaded a.preset e.layout e.cpu.mem := hImgEq ▸ hadm.imageRead
  have hpc0 : e.cpu.pc = e.layout.caller + 0#64 := by rw [hadm.pc]; simp [SeedEnv.layout, Layout.caller]
  have hmem0 : e.cpu.mem = m := funext hadm.memory
  have ha0_0 : e.cpu.reg 10#5 = addr a.state := by simpa [argsList, GetSeed.argsList] using hadm.argRegs 0 (by simp [argsList, GetSeed.argsList])
  have ha1_0 : e.cpu.reg 11#5 = addr a.epoch := by simpa [argsList, GetSeed.argsList] using hadm.argRegs 1 (by simp [argsList, GetSeed.argsList])
  have ha2_0 : e.cpu.reg 12#5 = addr a.domain_type := by simpa [argsList, GetSeed.argsList] using hadm.argRegs 2 (by simp [argsList, GetSeed.argsList])
  have ha3_0 : e.cpu.reg 13#5 = addr a.out := by simpa [argsList, GetSeed.argsList] using hadm.argRegs 3 (by simp [argsList, GetSeed.argsList])
  have hbound : e.bound = stackBoundVal := hadm.stackBound
  have hstkBounds : 0x80000000 + stackBoundVal ≤ (e.cpu.reg 2#5).toNat ∧ (e.cpu.reg 2#5).toNat ≤ 0x100000000 := by
    have h := hadm.stackRAM
    change 0x80000000 + stackBoundVal ≤ (e.cpu.reg 2).toNat ∧ (e.cpu.reg 2).toNat ≤ 0x100000000 at h
    simpa [show (2 : Reg) = 2#5 from rfl] using h
  have hspAl : (e.cpu.reg 2#5).toNat % 16 = 0 := hadm.spAligned
  let sp0 := e.cpu.reg 2#5
  let sp1 := sp0 - 112#64
  have hne : ∀ off < codeSize, e.layout.caller + BitVec.ofNat 64 off ≠ e.layout.mix ∧
      e.layout.caller + BitVec.ofNat 64 off ≠ e.layout.short := fun _ hoff => hLayout.outsideCallees hoff

  -- Step 0: 0x00 c.addi16sp sp, -112
  have hhw00 : expectedHalfAt e.layout a.preset 0 = 0x7159#16 := by
    rw [staticHalf e.layout a.preset 0 (by decide) (by decide) (by decide)]
    cases a.preset <;> decide
  have hexp00 : (executeSupported i_00).run (setNextPC e.sail (cpuAdvance e.cpu 2).pc) =
      .ok (.ExecuteAs (.Make_instruction_I (.ITYPE (0xf90#12, .Regidx 2#5, .Regidx 2#5, .ADDI))))
        (setNextPC e.sail (cpuAdvance e.cpu 2).pc) := by
    dsimp [i_00, executeSupported, executeScalar, sp]; rfl
  have hexec00 : (executeSupported (.Make_instruction_I (.ITYPE (0xf90#12, .Regidx 2#5, .Regidx 2#5, .ADDI)))).run
        (setNextPC e.sail (cpuAdvance e.cpu 2).pc) =
      .ok (.Retire_Success ())
        (writeGpr (setNextPC e.sail (cpuAdvance e.cpu 2).pc) 2#5 (e.cpu.reg 2#5 + ((0x39#6 : BitVec 6) +++ 0#4).signExtend 64)) := by
    have he := exec_ITYPE (setNextPC e.sail (cpuAdvance e.cpu 2).pc) e.cpu (hag0.regs.next _) 0xf90#12 2#5 2#5 .ADDI
    simpa only [show ((0xf90#12 : BitVec 12).signExtend 64) = ((0x39#6 : BitVec 6) +++ 0#4).signExtend 64 from by decide] using he
  obtain ⟨m1, hs1, hb1, hag1⟩ := step_rvc_gpr hb0 hag0 hcaller hbase8 hload0 0 hpc0 (by decide) (by decide)
    0x7159#16 hhw00 (by decide) i_00 (dec16_part1 e.sail hb0.misa).1 _ 2#5 _ hexp00 hexec00 rfl
  obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = cpuStep e.cpu i_00 := ⟨_, rfl⟩
  rw [← hs1_eq] at hag1
  have hs1_pc : s1.pc = e.layout.caller + 2#64 := by rw [hs1_eq]; simp [cpuStep, cpuPut, cpuAdvance, hpc0]
  have hs1_sp : s1.reg 2#5 = sp1 := by
    rw [hs1_eq, cpuStep, cpuPut_reg_eq _ (by decide),
      show ((0x39#6 : BitVec 6) +++ 0#4).signExtend 64 = (-112#64 : BitVec 64) from by decide,
      ← BitVec.sub_eq_add_neg]
  have hs1_reg {r : Reg} (hr2 : r ≠ 2#5) : s1.reg r = e.cpu.reg r := by
    rw [hs1_eq, cpuStep, cpuPut_reg_ne _ 2#5 r hr2]; rfl
  have hs1_mem : s1.mem = m := by rw [hs1_eq, cpuStep, cpuPut_mem, cpuAdvance_mem, hmem0]
  have hs1_load : CodeLoaded a.preset e.layout s1.mem := by rw [hs1_mem, ← hmem0]; exact hload0
  have hev0 : mkEvent e.cpu i_00 = { pc := e.layout.caller, sp := sp0, accesses := [], target := none } := by
    simp [mkEvent, instrAccesses, hpc0]; rfl

  -- Step 1: 0x02 c.sdsp ra, 96(sp)
  have hhw02 : expectedHalfAt e.layout a.preset 2 = 0xf086#16 := by
    rw [staticHalf e.layout a.preset 2 (by decide) (by decide) (by decide)]
    cases a.preset <;> decide
  have hs1_win96 : RAMWindow (s1.reg 2#5 + (12#6 +++ 0#3).zeroExtend 64) 8 := by
    rw [hs1_sp, show (12#6 +++ 0#3 : BitVec 9).zeroExtend 64 = 96#64 from by decide]
    exact stack_win_of_sub hstkBounds 96 8 (by omega)
  have hs1_al96 : (s1.reg 2#5 + (12#6 +++ 0#3).zeroExtend 64).toNat % 8 = 0 := by
    rw [hs1_sp, show (12#6 +++ 0#3 : BitVec 9).zeroExtend 64 = 96#64 from by decide]
    exact stack_align8_of_sub hstkBounds hspAl 96 (by omega) (by decide)
  obtain ⟨m2, hs2, hb2, hag2⟩ := step_rvc_sdsp hb1 hag1 hcaller hbase8 hs1_load 2 hs1_pc (by decide) (by decide)
    0xf086#16 hhw02 (by decide) 12#6 1#5 (dec16_part1 m1 hb1.misa).2.1 hs1_win96 hs1_al96
  obtain ⟨s2, hs2_eq⟩ : ∃ s2, s2 = cpuStep s1 i_02 := ⟨_, rfl⟩
  rw [← hs2_eq] at hag2
  have hs2_pc : s2.pc = e.layout.caller + 4#64 := by
    rw [hs2_eq, cpuStep]; simp [cpuAdvance, hs1_pc, BitVec.add_assoc]
  have hs2_reg (r : Reg) : s2.reg r = s1.reg r := by rw [hs2_eq, cpuStep]; rfl
  have hs2_mem : s2.mem = store64Mem m (sp1 + 96#64) (e.cpu.reg 1#5) := by
    rw [hs2_eq, cpuStep, hs1_mem, hs1_sp, hs1_reg (by decide),
      show (12#6 +++ 0#3 : BitVec 9).zeroExtend 64 = 96#64 from by decide]
  have hs2_load : CodeLoaded a.preset e.layout s2.mem := by
    rw [hs2_mem]; exact codeLoaded_store64_stack hLayout hbound hadm.stackApart (hmem0 ▸ hload0) hstkBounds 96 (by omega) _
  have hs2_slotRa : read64Mem s2.mem (sp1 + 96#64) = e.cpu.reg 1#5 := by
    rw [hs2_mem]
    have hfit96 : Fits (sp1 + 96#64).toNat 8 := by
      unfold Fits; rw [stack_add_toNat hstkBounds 96 (by omega)]; unfold stackBoundVal at hstkBounds; omega
    have had96 : addr (sp1 + 96#64).toNat = sp1 + 96#64 := by
      apply BitVec.eq_of_toNat_eq; unfold addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (sp1 + 96#64).isLt]
    rw [← had96]; exact read64Mem_store64Mem_same m _ _ hfit96
  have hs2_outside : ∀ q, ¬stack e q → s2.mem q = m q := fun q hnq => by
    rw [hs2_mem]; exact store64Mem_outside_stack hbound hstkBounds 96 (by omega) _ q hnq
  have hev1 : mkEvent s1 i_02 = { pc := e.layout.caller + 2#64, sp := sp1, accesses := [⟨true, sp1 + 96#64, 8⟩], target := none } := by
    simp [mkEvent, instrAccesses, hs1_pc, hs1_sp]

  -- Step 2: 0x04 ld t0, 0(a1)
  have hw04 : expectedWordAt e.layout a.preset 4 = 0x0005b283#32 := by
    rw [staticWord e.layout a.preset 4 (by decide) (by decide) (by decide)]
    cases a.preset <;> decide
  have hnr04 : isRVC (expectedHalfAt e.layout a.preset 4) = false := by
    rw [staticHalf e.layout a.preset 4 (by decide) (by decide) (by decide)]
    cases a.preset <;> decide
  obtain ⟨_, _, hEAlign, hEFits, _⟩ := hent
  have hEWin : RAMWindow (addr a.epoch) 8 := ramWindow_8_of_pointwise a.epoch hEFits fun j hj => by
    have hr_ep : spec.readable m a (addr a.epoch + BitVec.ofNat 64 j) :=
      Or.inr (Or.inl (by simpa only [Nat.add_zero] using addr_within_sub hEFits (off := 0) (by omega) hj))
    exact hcrEq ▸ hadm.readPerm _ hr_ep
  have hESpan : canReadSpan ramWindowPred (addr a.epoch) 8 = true := canReadSpan_of_ramWindow _ 8 hEWin
  have hs2_a1 : s2.reg 11#5 = addr a.epoch := by rw [hs2_reg, hs1_reg (by decide), ha1_0]
  have hs2_t0_exec : (executeSupported i_04).run (setNextPC m2 (cpuAdvance s2 4).pc) =
      .ok (.Retire_Success ())
        (writeGpr (setNextPC m2 (cpuAdvance s2 4).pc) 5#5 (read64Mem s2.mem (s2.reg 11#5 + (0#12 : BitVec 12).signExtend 64))) := by
    have halE : (s2.reg 11#5 + (0#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
      rw [hs2_a1, show (0#12 : BitVec 12).signExtend 64 = 0#64 from by decide, BitVec.add_zero,
        addr_toNat_eq (by unfold Fits at hEFits; omega)]
      exact hEAlign
    have hwinE' : RAMWindow (s2.reg 11#5 + (0#12 : BitVec 12).signExtend 64) 8 := by
      rw [hs2_a1, show (0#12 : BitVec 12).signExtend 64 = 0#64 from by decide, BitVec.add_zero]; exact hEWin
    have hspanE' : canReadSpan ramWindowPred (s2.reg 11#5 + (0#12 : BitVec 12).signExtend 64) 8 = true := by
      rw [hs2_a1, show (0#12 : BitVec 12).signExtend 64 = 0#64 from by decide, BitVec.add_zero]; exact hESpan
    exact execute_LOAD8_RAM (setNextPC m2 (cpuAdvance s2 4).pc) s2 11#5 5#5 0#12
      (hb2.of_system (SystemRegistersAgree.setNextPC m2 _)) (hag2.regs.next _)
      (hag2.ram.of_mem_eq rfl) hwinE' halE hspanE'
  obtain ⟨m3, hs3, hb3, hag3⟩ := step_base_gpr hb2 hag2 hcaller hbase8 hs2_load 4 hs2_pc (by decide) (by decide)
    0x0005b283#32 hw04 hnr04 i_04 (dec32_04 m2 hb2.privilege hb2.security) 5#5 _ hs2_t0_exec rfl
  obtain ⟨s3, hs3_eq⟩ : ∃ s3, s3 = cpuStep s2 i_04 := ⟨_, rfl⟩
  rw [← hs3_eq] at hag3
  have hs3_pc : s3.pc = e.layout.caller + 8#64 := by rw [hs3_eq, cpuStep, cpuPut_pc]; simp [cpuAdvance, hs2_pc, BitVec.add_assoc]
  have hs3_mem : s3.mem = s2.mem := by rw [hs3_eq, cpuStep, cpuPut_mem, cpuAdvance_mem]
  have hs3_load : CodeLoaded a.preset e.layout s3.mem := by rw [hs3_mem]; exact hs2_load
  have hs3_t0 : s3.reg 5#5 = BitVec.ofNat 64 (u64At m a.epoch) := by
    rw [hs3_eq, cpuStep, cpuPut_reg_eq _ (by decide), hs2_a1, show (0#12 : BitVec 12).signExtend 64 = 0#64 from by decide, BitVec.add_zero]
    have hmem_e : read64Mem s2.mem (addr a.epoch) = read64Mem m (addr a.epoch) := by
      apply read64Mem_congr_bytes
      intro j hj
      apply hs2_outside; intro hst
      have hr_ep : spec.readable m a (addr a.epoch + BitVec.ofNat 64 j) :=
        Or.inr (Or.inl (by simpa only [Nat.add_zero] using addr_within_sub hEFits (off := 0) (by omega) hj))
      exact (hadm.stackApart _ hst).2.1 hr_ep
    rw [hmem_e]
    exact read64Mem_eq_ofNat_u64At m a.epoch hEFits
  have hs3_reg {r : Reg} (hr5 : r ≠ 5#5) : s3.reg r = s2.reg r := by
    rw [hs3_eq, cpuStep, cpuPut_reg_ne _ 5#5 r hr5]; rfl
  have hev2 : mkEvent s2 i_04 = { pc := e.layout.caller + 4#64, sp := sp1, accesses := [⟨false, addr a.epoch, 8⟩], target := none } := by
    simp [mkEvent, instrAccesses, hs2_pc, hs2_a1, hs2_reg, hs1_sp,
      show (0#12 : BitVec 12).signExtend 64 = 0#64 from by decide, BitVec.add_zero]

  -- Steps at 0x08..0x0a: set t1 := BitVec.ofNat 64 (epochsPerHistoricalVector a.preset)
  have hmid : ∃ mMid sMid midEvs,
      ScalarBoard mMid ∧ StateAgrees ramWindowPred mMid sMid ∧
      sMid.pc = e.layout.caller + 12#64 ∧
      sMid.mem = s2.mem ∧
      sMid.reg 5#5 = BitVec.ofNat 64 (u64At m a.epoch) ∧
      sMid.reg 6#5 = BitVec.ofNat 64 (epochsPerHistoricalVector a.preset) ∧
      sMid.reg 1#5 = e.cpu.reg 1#5 ∧
      sMid.reg 2#5 = sp1 ∧
      sMid.reg 10#5 = addr a.state ∧
      sMid.reg 11#5 = addr a.epoch ∧
      sMid.reg 12#5 = addr a.domain_type ∧
      sMid.reg 13#5 = addr a.out ∧
      (∀ r ∈ ([14, 15, 16, 17] : List Nat), sMid.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      (∀ r ∈ lp64dPreservedRegs, sMid.reg (BitVec.ofNat 5 r) =
        if r = 2 then sp1 else e.cpu.reg (BitVec.ofNat 5 r)) ∧
      (∀ mf f tailEvs,
        SailWalk e.layout mMid sMid mf f tailEvs →
        SailWalk e.layout m3 s3 mf f (midEvs ++ tailEvs)) ∧
      midEvs = [ { pc := e.layout.caller + 8#64, sp := sp1, accesses := [], target := none } ] := by
    cases hp : a.preset
    · -- mainnet: 0x08 im_08
      have hload3M : CodeLoaded .mainnet e.layout s3.mem := hp ▸ hs3_load
      have hw08 : expectedWordAt e.layout .mainnet 8 = 0x00010337#32 := by
        rw [staticWord e.layout .mainnet 8 (by decide) (by decide) (by decide)]
        decide
      have hnr08 : isRVC (expectedHalfAt e.layout .mainnet 8) = false := by
        rw [staticHalf e.layout .mainnet 8 (by decide) (by decide) (by decide)]
        decide
      have hexec08 := exec_LUI_c (setNextPC m3 (cpuAdvance s3 4).pc) 0x10#6 6#5
      obtain ⟨m4, hs4, hb4, hag4⟩ := step_base_gpr hb3 hag3 hcaller hbase8 hload3M 8 hs3_pc (by decide) (by decide)
        0x00010337#32 hw08 hnr08 im_08 (dec32_m08 m3 hb3.privilege hb3.security) 6#5 _ hexec08 rfl
      obtain ⟨s4, hs4_eq⟩ : ∃ s4, s4 = cpuStep s3 im_08 := ⟨_, rfl⟩
      rw [← hs4_eq] at hag4
      have hs4_pc : s4.pc = e.layout.caller + 12#64 := by rw [hs4_eq, cpuStep, cpuPut_pc]; simp [cpuAdvance, hs3_pc, BitVec.add_assoc]
      have hs4_mem : s4.mem = s2.mem := by rw [hs4_eq, cpuStep, cpuPut_mem, cpuAdvance_mem, hs3_mem]
      have hs4_t1 : s4.reg 6#5 = BitVec.ofNat 64 (epochsPerHistoricalVector .mainnet) := by
        rw [hs4_eq, cpuStep, cpuPut_reg_eq _ (by decide)]; decide
      have hs4_reg {r : Reg} (hr6 : r ≠ 6#5) : s4.reg r = s3.reg r := by
        rw [hs4_eq, cpuStep, cpuPut_reg_ne _ 6#5 r hr6]; rfl
      have hs4_sp : s4.reg 2#5 = sp1 := by rw [hs4_reg (by decide), hs3_reg (by decide), hs2_reg, hs1_sp]
      have hev3 : mkEvent s3 im_08 = { pc := e.layout.caller + 8#64, sp := sp1, accesses := [], target := none } := by
        simp [mkEvent, instrAccesses, hs3_pc, hs3_reg (r := 2#5) (by decide), hs2_reg, hs1_sp]
      refine ⟨m4, s4, [mkEvent s3 im_08], hb4, hag4, hs4_pc, hs4_mem,
        by rw [hs4_reg (by decide), hs3_t0],
        hs4_t1,
        by rw [hs4_reg (by decide), hs3_reg (by decide), hs2_reg, hs1_reg (by decide)],
        hs4_sp,
        by rw [hs4_reg (by decide), hs3_reg (by decide), hs2_reg, hs1_reg (by decide), ha0_0],
        by rw [hs4_reg (by decide), hs3_reg (by decide), hs2_a1],
        by rw [hs4_reg (by decide), hs3_reg (by decide), hs2_reg, hs1_reg (by decide), ha2_0],
        by rw [hs4_reg (by decide), hs3_reg (by decide), hs2_reg, hs1_reg (by decide), ha3_0],
        fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl
          · rw [hs4_reg (by decide), hs3_reg (by decide), hs2_reg, hs1_reg (by decide)]
          · rw [hs4_reg (by decide), hs3_reg (by decide), hs2_reg, hs1_reg (by decide)]
          · rw [hs4_reg (by decide), hs3_reg (by decide), hs2_reg, hs1_reg (by decide)]
          · rw [hs4_reg (by decide), hs3_reg (by decide), hs2_reg, hs1_reg (by decide)],
        fun r hr => by
          by_cases hr2 : r = 2
          · subst hr2; simp only [↓reduceIte, hs4_sp]
          · simp only [hr2, ↓reduceIte]
            have hne := lp64d_preserved_ne hr hr2
            rw [hs4_reg hne.2.2.2.2.1, hs3_reg hne.2.2.2.1, hs2_reg, hs1_reg hne.2.2.1],
        fun mf f tailEvs htail =>
          SailWalk.step' (by rw [hs3_pc]; exact (hne 8 (by decide)).1) (by rw [hs3_pc]; exact (hne 8 (by decide)).2)
            hs4 rfl hs4_eq hag4 htail,
        by rw [hev3]⟩
    · -- minimal: 0x08 in_08
      have hload3N : CodeLoaded .minimal e.layout s3.mem := hp ▸ hs3_load
      have hw08 : expectedWordAt e.layout .minimal 8 = 0x04000313#32 := by
        rw [staticWord e.layout .minimal 8 (by decide) (by decide) (by decide)]
        decide
      have hnr08 : isRVC (expectedHalfAt e.layout .minimal 8) = false := by
        rw [staticHalf e.layout .minimal 8 (by decide) (by decide) (by decide)]
        decide
      have hexec08 : (executeSupported in_08).run (setNextPC m3 (cpuAdvance s3 4).pc) =
          .ok (.Retire_Success ())
            (writeGpr (setNextPC m3 (cpuAdvance s3 4).pc) 6#5 (s3.reg 0#5 + (0x040#12 : BitVec 12).signExtend 64)) :=
        exec_ITYPE (setNextPC m3 (cpuAdvance s3 4).pc) s3 (hag3.regs.next _) 0x040#12 0#5 6#5 .ADDI
      obtain ⟨m4, hs4, hb4, hag4⟩ := step_base_gpr hb3 hag3 hcaller hbase8 hload3N 8 hs3_pc (by decide) (by decide)
        0x04000313#32 hw08 hnr08 in_08 (dec32_n08 m3 hb3.privilege hb3.security) 6#5 _ hexec08 rfl
      obtain ⟨s4, hs4_eq⟩ : ∃ s4, s4 = cpuStep s3 in_08 := ⟨_, rfl⟩
      rw [← hs4_eq] at hag4
      have hs4_pc : s4.pc = e.layout.caller + 12#64 := by rw [hs4_eq, cpuStep, cpuPut_pc]; simp [cpuAdvance, hs3_pc, BitVec.add_assoc]
      have hs4_mem : s4.mem = s2.mem := by rw [hs4_eq, cpuStep, cpuPut_mem, cpuAdvance_mem, hs3_mem]
      have hs4_t1 : s4.reg 6#5 = BitVec.ofNat 64 (epochsPerHistoricalVector .minimal) := by
        rw [hs4_eq, cpuStep, cpuPut_reg_eq _ (by decide), show s3.reg 0#5 = 0#64 from rfl]; decide
      have hs4_reg {r : Reg} (hr6 : r ≠ 6#5) : s4.reg r = s3.reg r := by
        rw [hs4_eq, cpuStep, cpuPut_reg_ne _ 6#5 r hr6]; rfl
      have hs4_sp : s4.reg 2#5 = sp1 := by rw [hs4_reg (by decide), hs3_reg (by decide), hs2_reg, hs1_sp]
      have hev3 : mkEvent s3 in_08 = { pc := e.layout.caller + 8#64, sp := sp1, accesses := [], target := none } := by
        simp [mkEvent, instrAccesses, hs3_pc, hs3_reg (r := 2#5) (by decide), hs2_reg, hs1_sp]
      refine ⟨m4, s4, [mkEvent s3 in_08], hb4, hag4, hs4_pc, hs4_mem,
        by rw [hs4_reg (by decide), hs3_t0],
        hs4_t1,
        by rw [hs4_reg (by decide), hs3_reg (by decide), hs2_reg, hs1_reg (by decide)],
        hs4_sp,
        by rw [hs4_reg (by decide), hs3_reg (by decide), hs2_reg, hs1_reg (by decide), ha0_0],
        by rw [hs4_reg (by decide), hs3_reg (by decide), hs2_a1],
        by rw [hs4_reg (by decide), hs3_reg (by decide), hs2_reg, hs1_reg (by decide), ha2_0],
        by rw [hs4_reg (by decide), hs3_reg (by decide), hs2_reg, hs1_reg (by decide), ha3_0],
        fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl
          · rw [hs4_reg (by decide), hs3_reg (by decide), hs2_reg, hs1_reg (by decide)]
          · rw [hs4_reg (by decide), hs3_reg (by decide), hs2_reg, hs1_reg (by decide)]
          · rw [hs4_reg (by decide), hs3_reg (by decide), hs2_reg, hs1_reg (by decide)]
          · rw [hs4_reg (by decide), hs3_reg (by decide), hs2_reg, hs1_reg (by decide)],
        fun r hr => by
          by_cases hr2 : r = 2
          · subst hr2; simp only [↓reduceIte, hs4_sp]
          · simp only [hr2, ↓reduceIte]
            have hne := lp64d_preserved_ne hr hr2
            rw [hs4_reg hne.2.2.2.2.1, hs3_reg hne.2.2.2.1, hs2_reg, hs1_reg hne.2.2.1],
        fun mf f tailEvs htail =>
          SailWalk.step' (by rw [hs3_pc]; exact (hne 8 (by decide)).1) (by rw [hs3_pc]; exact (hne 8 (by decide)).2)
            hs4 rfl hs4_eq hag4 htail,
        by rw [hev3]⟩

  obtain ⟨mMid, sMid, midEvs, hbMid, hagMid, hsMid_pc, hsMid_mem, hsMid_t0, hsMid_t1,
    hsMid_ra, hsMid_sp, hsMid_a0, hsMid_a1, hsMid_a2, hsMid_a3, hsMid_rest, hsMid_pres, hMidWalk, hMidEvs⟩ := hmid
  have hsMid_load : CodeLoaded a.preset e.layout sMid.mem := by rw [hsMid_mem]; exact hs2_load

  -- Step at 0x0c: c.add t1, t0
  have hhw0c : expectedHalfAt e.layout a.preset 12 = 0x9316#16 := by
    rw [staticHalf e.layout a.preset 12 (by decide) (by decide) (by decide)]
    cases a.preset <;> decide
  have hexp0c : (executeSupported i_0c).run (setNextPC mMid (cpuAdvance sMid 2).pc) =
      .ok (.ExecuteAs (.Make_instruction_R (.RTYPE (.Regidx 5#5, .Regidx 6#5, .Regidx 6#5, .ADD))))
        (setNextPC mMid (cpuAdvance sMid 2).pc) := by
    dsimp [i_0c, executeSupported, executeScalar]
  have hexec0c := exec_RTYPE (setNextPC mMid (cpuAdvance sMid 2).pc) sMid (hagMid.regs.next _) 5#5 6#5 6#5 .ADD
  obtain ⟨mAdd, hsAdd, hbAdd, hagAdd⟩ := step_rvc_gpr hbMid hagMid hcaller hbase8 hsMid_load 12 hsMid_pc
    (by decide) (by decide) 0x9316#16 hhw0c (by decide) i_0c (dec16_part1 mMid hbMid.misa).2.2.2.2.1
    _ 6#5 _ hexp0c hexec0c rfl
  obtain ⟨sAdd, hsAdd_eq⟩ : ∃ sAdd, sAdd = cpuStep sMid i_0c := ⟨_, rfl⟩
  rw [← hsAdd_eq] at hagAdd
  have hsAdd_pc : sAdd.pc = e.layout.caller + 0x0e#64 := by rw [hsAdd_eq, cpuStep, cpuPut_pc]; simp [cpuAdvance, hsMid_pc, BitVec.add_assoc]
  have hsAdd_mem : sAdd.mem = s2.mem := by rw [hsAdd_eq, cpuStep, cpuPut_mem, cpuAdvance_mem, hsMid_mem]
  have hsAdd_load : CodeLoaded a.preset e.layout sAdd.mem := by rw [hsAdd_mem]; exact hs2_load
  have hsAdd_t1 : sAdd.reg 6#5 = BitVec.ofNat 64 (u64At m a.epoch + epochsPerHistoricalVector a.preset) := by
    rw [hsAdd_eq, cpuStep, cpuPut_reg_eq _ (by decide), hsMid_t1, hsMid_t0,
      ← BitVec.ofNat_add, Nat.add_comm]
  have hsAdd_reg {r : Reg} (hr6 : r ≠ 6#5) : sAdd.reg r = sMid.reg r := by
    rw [hsAdd_eq, cpuStep, cpuPut_reg_ne _ 6#5 r hr6]; rfl
  have hevAdd : mkEvent sMid i_0c = { pc := e.layout.caller + 12#64, sp := sp1, accesses := [], target := none } := by
    simp [mkEvent, instrAccesses, hsMid_pc, hsMid_sp]

  -- Step at 0x0e: bltu t1, t0, +94
  obtain ⟨mBr, hsBr, hbBr, hagBr⟩ := step_i_0e hbAdd hagAdd hcaller hbase8 hsAdd_load hsAdd_pc
  obtain ⟨sBr, hsBr_eq⟩ : ∃ sBr, sBr = cpuStep sAdd i_0e := ⟨_, rfl⟩
  rw [← hsBr_eq] at hagBr
  have hsBr_reg (r : Reg) : sBr.reg r = sAdd.reg r := by
    rw [hsBr_eq, cpuStep]
    split <;> simp [CPU.reg, cpuAdvance]
  have hsBr_t0 : sBr.reg 5#5 = BitVec.ofNat 64 (u64At m a.epoch) := by
    rw [hsBr_reg, hsAdd_reg (by decide), hsMid_t0]
  have hsBr_t1 : sBr.reg 6#5 = BitVec.ofNat 64 (u64At m a.epoch + epochsPerHistoricalVector a.preset) := by
    rw [hsBr_reg, hsAdd_t1]
  have hlt_iff : (sAdd.reg 6#5).toNat < (sAdd.reg 5#5).toNat ↔
      u64At m a.epoch + epochsPerHistoricalVector a.preset ≥ 2 ^ 64 := by
    have hlt_ep : u64At m a.epoch < 2 ^ 64 := u64At_lt m a.epoch
    have hlt_off : epochsPerHistoricalVector a.preset < 2 ^ 64 := by cases a.preset <;> decide
    have hs5 : (sAdd.reg 5#5).toNat = u64At m a.epoch := by
      rw [hsAdd_reg (by decide), hsMid_t0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_ep]
    have hs6 : (sAdd.reg 6#5).toNat = (u64At m a.epoch + epochsPerHistoricalVector a.preset) % 2 ^ 64 := by
      rw [hsAdd_t1, BitVec.toNat_ofNat]
    rw [hs5, hs6]
    by_cases hge : u64At m a.epoch + epochsPerHistoricalVector a.preset ≥ 2 ^ 64
    · have hmod : (u64At m a.epoch + epochsPerHistoricalVector a.preset) % 2 ^ 64 =
          u64At m a.epoch + epochsPerHistoricalVector a.preset - 2 ^ 64 := by omega
      rw [hmod]; constructor <;> intro _ <;> omega
    · have hmod : (u64At m a.epoch + epochsPerHistoricalVector a.preset) % 2 ^ 64 =
          u64At m a.epoch + epochsPerHistoricalVector a.preset := Nat.mod_eq_of_lt (by omega)
      rw [hmod]; constructor <;> intro h <;> omega
  have hsBr_pc : sBr.pc = e.layout.caller + if u64At m a.epoch + epochsPerHistoricalVector a.preset ≥ 2 ^ 64 then 0x6c#64 else 0x12#64 := by
    rw [hsBr_eq, cpuStep]
    by_cases hge : u64At m a.epoch + epochsPerHistoricalVector a.preset ≥ 2 ^ 64
    · have hlt := hlt_iff.mpr hge
      simp only [hlt, ↓reduceIte, hge, hsAdd_pc, BitVec.add_assoc,
        show (14#64 + (94#13 : BitVec 13).signExtend 64 : Addr) = 0x6c#64 from rfl]
    · have hnlt : ¬((sAdd.reg 6#5).toNat < (sAdd.reg 5#5).toNat) := mt hlt_iff.mp hge
      simp only [hnlt, ↓reduceIte, hge, cpuAdvance, hsAdd_pc, BitVec.add_assoc]
      rfl
  have hsBr_mem : sBr.mem = s2.mem := by
    rw [hsBr_eq, cpuStep]
    by_cases hlt : (sAdd.reg 6#5).toNat < (sAdd.reg 5#5).toNat <;> simp [hlt, cpuAdvance, hsAdd_mem]
  have hevBr : mkEvent sAdd i_0e = { pc := e.layout.caller + 14#64, sp := sp1, accesses := [], target := none } := by
    simp [mkEvent, instrAccesses, hsAdd_pc, hsAdd_reg (r := 2#5) (by decide), hsMid_sp]
  have hPost : PrefixPost e m a sBr :=
    { pc := hsBr_pc
      ra := by rw [hsBr_reg, hsAdd_reg (by decide), hsMid_ra]
      sp := by rw [hsBr_reg, hsAdd_reg (by decide), hsMid_sp]
      t0 := hsBr_t0
      t1 := hsBr_t1
      a0 := by rw [hsBr_reg, hsAdd_reg (by decide), hsMid_a0]
      a1 := by rw [hsBr_reg, hsAdd_reg (by decide), hsMid_a1]
      a2 := by rw [hsBr_reg, hsAdd_reg (by decide), hsMid_a2]
      a3 := by rw [hsBr_reg, hsAdd_reg (by decide), hsMid_a3]
      rest14_17 := fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl <;>
        · rw [hsBr_reg, hsAdd_reg (by decide)]; exact hsMid_rest _ (by decide)
      pres := fun r hr => by
        rw [hsBr_reg]
        by_cases hr2 : r = 2
        · subst hr2; simp only [↓reduceIte, hsAdd_reg (r := 2#5) (by decide), hsMid_sp]; rfl
        · simp only [hr2, ↓reduceIte]
          rw [hsAdd_reg (lp64d_preserved_ne hr hr2).2.2.2.2.1]
          simpa [hr2] using hsMid_pres r hr
      loaded := by rw [hsBr_mem]; exact hs2_load
      slotRa := by rw [hsBr_mem]; exact hs2_slotRa
      outside := fun q hq => by rw [hsBr_mem]; exact hs2_outside q hq }
  refine ⟨mBr, sBr, hbBr, hagBr, hPost, fun mf f tailEvs htail => ?_⟩
  have wBr := SailWalk.step' (by rw [hsAdd_pc]; exact (hne 14 (by decide)).1) (by rw [hsAdd_pc]; exact (hne 14 (by decide)).2)
    hsBr rfl hsBr_eq hagBr htail
  have wAdd := SailWalk.step' (by rw [hsMid_pc]; exact (hne 12 (by decide)).1) (by rw [hsMid_pc]; exact (hne 12 (by decide)).2)
    hsAdd rfl hsAdd_eq hagAdd wBr
  have wMid := hMidWalk mf f _ wAdd
  have w2 := SailWalk.step' (by rw [hs2_pc]; exact (hne 4 (by decide)).1) (by rw [hs2_pc]; exact (hne 4 (by decide)).2)
    hs3 rfl hs3_eq hag3 wMid
  have w1 := SailWalk.step' (by rw [hs1_pc]; exact (hne 2 (by decide)).1) (by rw [hs1_pc]; exact (hne 2 (by decide)).2)
    hs2 rfl hs2_eq hag2 w2
  have w0 := SailWalk.step' (by rw [hpc0]; exact (hne 0 (by decide)).1) (by rw [hpc0]; exact (hne 0 (by decide)).2)
    hs1 rfl hs1_eq hag1 w1
  rw [hev0, hev1, hev2, hMidEvs, hevAdd, hevBr] at w0
  exact w0

/-! ### Overflow Path (`0x66..0x6c`) -/

def ovTailEvents (base sp0 : Addr) : List Event :=
  let sp1 := sp0 - 112#64
  [ { pc := base + 0x6c#64, sp := sp1, accesses := [], target := none }
  , { pc := base + 0x6e#64, sp := sp1, accesses := [⟨false, sp1 + 96#64, 8⟩], target := none }
  , { pc := base + 0x70#64, sp := sp1, accesses := [], target := none }
  , { pc := base + 0x72#64, sp := sp0, accesses := [], target := none } ]

private theorem eval_ov {e : SeedEnv}
    {m : Lantern.Reference.Memory} {a : Args} (hr : RunEnv e m a)
    {mp : SailMachine} {sp_p : CPU}
    (hb : ScalarBoard mp) (hag : StateAgrees ramWindowPred mp sp_p) (hpfx : PrefixPost e m a sp_p)
    (hov : u64At m a.epoch + epochsPerHistoricalVector a.preset ≥ 2 ^ 64) :
    ∃ mf f,
      ScalarBoard mf ∧ StateAgrees ramWindowPred mf f ∧
      SailWalk e.layout mp sp_p mf f (ovTailEvents e.layout.caller (e.cpu.reg 2#5)) ∧
      f.pc = e.cpu.reg 1#5 ∧
      f.reg 10#5 = 4#64 ∧
      (∀ r ∈ lp64dPreservedRegs, f.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      (∀ q, ¬stack e q → f.mem q = m q) := by
  obtain ⟨hfix, hadm, _⟩ := hr
  rcases hfix with ⟨hLayout, _, _, _, hPlacedEq, _, _, _, _⟩
  have hbase8 := hLayout.callerAligned
  have hcaller := hLayout.callerRAM
  have hplaced0 : RAMWindow e.base e.textBytes := hPlacedEq ▸ hadm.placed
  have hstkBounds : 0x80000000 + stackBoundVal ≤ (e.cpu.reg 2#5).toNat ∧ (e.cpu.reg 2#5).toNat ≤ 0x100000000 := by
    have h := hadm.stackRAM
    change 0x80000000 + stackBoundVal ≤ (e.cpu.reg 2).toNat ∧ (e.cpu.reg 2).toNat ≤ 0x100000000 at h
    simpa [show (2 : Reg) = 2#5 from rfl] using h
  have hspAl : (e.cpu.reg 2#5).toNat % 16 = 0 := hadm.spAligned
  let sp0 := e.cpu.reg 2#5
  let sp1 := sp0 - 112#64
  have hne : ∀ off < codeSize, e.layout.caller + BitVec.ofNat 64 off ≠ e.layout.mix ∧
      e.layout.caller + BitVec.ofNat 64 off ≠ e.layout.short := fun _ hoff => hLayout.outsideCallees hoff
  have hpc66 : sp_p.pc = e.layout.caller + 0x6c#64 := by rw [hpfx.pc, ite_eq_left hov]

  -- 0x6c: i_66 (c.li a0, 4)
  have hhw66 : expectedHalfAt e.layout a.preset 0x6c = 0x4511#16 := by
    rw [staticHalf e.layout a.preset 0x6c (by decide) (by decide) (by decide)]
    cases a.preset <;> decide
  have hexp66 : (executeSupported i_66).run (setNextPC mp (cpuAdvance sp_p 2).pc) =
      .ok (.ExecuteAs (.Make_instruction_I (.ITYPE ((4#6 : BitVec 6).signExtend 12, .Regidx 0#5, .Regidx 10#5, .ADDI))))
        (setNextPC mp (cpuAdvance sp_p 2).pc) := by
    dsimp [i_66, executeSupported, executeScalar, zreg]; rfl
  have hexec66 : (executeSupported (.Make_instruction_I (.ITYPE ((4#6 : BitVec 6).signExtend 12, .Regidx 0#5, .Regidx 10#5, .ADDI)))).run
        (setNextPC mp (cpuAdvance sp_p 2).pc) =
      .ok (.Retire_Success ())
        (writeGpr (setNextPC mp (cpuAdvance sp_p 2).pc) 10#5 ((4#6 : BitVec 6).signExtend 64)) := by
    have he := exec_ITYPE (setNextPC mp (cpuAdvance sp_p 2).pc) sp_p (hag.regs.next _) ((4#6 : BitVec 6).signExtend 12) 0#5 10#5 .ADDI
    simpa only [show sp_p.reg 0#5 = 0#64 from rfl, BitVec.zero_add,
      show ((4#6 : BitVec 6).signExtend 12).signExtend 64 = (4#6 : BitVec 6).signExtend 64 from by decide] using he
  obtain ⟨m1, hs1, hb1, hag1⟩ := step_rvc_gpr hb hag hcaller hbase8 hpfx.loaded 0x6c hpc66 (by decide) (by decide)
    0x4511#16 hhw66 (by decide) i_66 (dec16_part2 mp hb.misa).2.2.2.2.2 _ 10#5 _ hexp66 hexec66 rfl
  obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = cpuStep sp_p i_66 := ⟨_, rfl⟩
  rw [← hs1_eq] at hag1
  have hs1_pc : s1.pc = e.layout.caller + 0x6e#64 := by rw [hs1_eq, cpuStep, cpuPut_pc]; simp [cpuAdvance, hpc66, BitVec.add_assoc]
  have hs1_mem : s1.mem = sp_p.mem := by rw [hs1_eq, cpuStep, cpuPut_mem, cpuAdvance_mem]
  have hs1_load : CodeLoaded a.preset e.layout s1.mem := by rw [hs1_mem]; exact hpfx.loaded
  have hs1_a0 : s1.reg 10#5 = 4#64 := by rw [hs1_eq, cpuStep, cpuPut_reg_eq _ (by decide)]; decide
  have hs1_reg {r : Reg} (hr10 : r ≠ 10#5) : s1.reg r = sp_p.reg r := by
    rw [hs1_eq, cpuStep, cpuPut_reg_ne _ 10#5 r hr10]; rfl
  have hs1_sp : s1.reg 2#5 = sp1 := (hs1_reg (by decide)).trans hpfx.sp
  have hev1 : mkEvent sp_p i_66 = { pc := e.layout.caller + 0x6c#64, sp := sp1, accesses := [], target := none } := by
    simp [mkEvent, instrAccesses, hpc66, hpfx.sp]; rfl

  -- 0x6e: i_60 (c.ldsp ra, 96(sp))
  have hhw68 : expectedHalfAt e.layout a.preset 0x6e = 0x7086#16 := by
    rw [staticHalf e.layout a.preset 0x6e (by decide) (by decide) (by decide)]
    cases a.preset <;> decide
  have hs1_win96 : RAMWindow (s1.reg 2#5 + (12#6 +++ 0#3).zeroExtend 64) 8 := by
    rw [hs1_sp, show (12#6 +++ 0#3 : BitVec 9).zeroExtend 64 = 96#64 from by decide]
    exact stack_win_of_sub hstkBounds 96 8 (by omega)
  have hs1_al96 : (s1.reg 2#5 + (12#6 +++ 0#3).zeroExtend 64).toNat % 8 = 0 := by
    rw [hs1_sp, show (12#6 +++ 0#3 : BitVec 9).zeroExtend 64 = 96#64 from by decide]
    exact stack_align8_of_sub hstkBounds hspAl 96 (by omega) (by decide)
  obtain ⟨m2, hs2, hb2, hag2⟩ := step_rvc_ldsp hb1 hag1 hcaller hbase8 hs1_load 0x6e hs1_pc (by decide) (by decide)
    0x7086#16 hhw68 (by decide) 12#6 1#5 (dec16_part2 m1 hb1.misa).2.2.1 hs1_win96 hs1_al96
  obtain ⟨s2, hs2_eq⟩ : ∃ s2, s2 = cpuStep s1 i_60 := ⟨_, rfl⟩
  rw [← hs2_eq] at hag2
  have hs2_pc : s2.pc = e.layout.caller + 0x70#64 := by rw [hs2_eq, cpuStep, cpuPut_pc]; simp [cpuAdvance, hs1_pc, BitVec.add_assoc]
  have hs2_mem : s2.mem = sp_p.mem := by rw [hs2_eq, cpuStep, cpuPut_mem, cpuAdvance_mem, hs1_mem]
  have hs2_load : CodeLoaded a.preset e.layout s2.mem := by rw [hs2_mem]; exact hpfx.loaded
  have hs2_ra : s2.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs2_eq, cpuStep, cpuPut_reg_eq _ (by decide), hs1_sp, hs1_mem,
      show (12#6 +++ 0#3 : BitVec 9).zeroExtend 64 = 96#64 from by decide, hpfx.slotRa]
  have hs2_reg {r : Reg} (hr1 : r ≠ 1#5) : s2.reg r = s1.reg r := by
    rw [hs2_eq, cpuStep, cpuPut_reg_ne _ 1#5 r hr1]; rfl
  have hs2_sp : s2.reg 2#5 = sp1 := (hs2_reg (by decide)).trans hs1_sp
  have hev2 : mkEvent s1 i_60 = { pc := e.layout.caller + 0x6e#64, sp := sp1, accesses := [⟨false, sp1 + 96#64, 8⟩], target := none } := by
    simp [mkEvent, instrAccesses, hs1_pc, hs1_sp]

  -- 0x70: i_62 (c.addi16sp 112)
  have hhw6a : expectedHalfAt e.layout a.preset 0x70 = 0x6165#16 := by
    rw [staticHalf e.layout a.preset 0x70 (by decide) (by decide) (by decide)]
    cases a.preset <;> decide
  have hexp6a : (executeSupported i_62).run (setNextPC m2 (cpuAdvance s2 2).pc) =
      .ok (.ExecuteAs (.Make_instruction_I (.ITYPE ((7#6 +++ 0#4 : BitVec 10).signExtend 12, .Regidx 2#5, .Regidx 2#5, .ADDI))))
        (setNextPC m2 (cpuAdvance s2 2).pc) := by
    dsimp [i_62, executeSupported, executeScalar, sp]; rfl
  have hexec6a : (executeSupported (.Make_instruction_I (.ITYPE ((7#6 +++ 0#4 : BitVec 10).signExtend 12, .Regidx 2#5, .Regidx 2#5, .ADDI)))).run
        (setNextPC m2 (cpuAdvance s2 2).pc) =
      .ok (.Retire_Success ())
        (writeGpr (setNextPC m2 (cpuAdvance s2 2).pc) 2#5 (s2.reg 2#5 + (7#6 +++ 0#4 : BitVec 10).signExtend 64)) := by
    have he := exec_ITYPE (setNextPC m2 (cpuAdvance s2 2).pc) s2 (hag2.regs.next _) ((7#6 +++ 0#4 : BitVec 10).signExtend 12) 2#5 2#5 .ADDI
    simpa only [show (((7#6 +++ 0#4 : BitVec 10).signExtend 12).signExtend 64) = (7#6 +++ 0#4 : BitVec 10).signExtend 64 from by decide] using he
  obtain ⟨m3, hs3, hb3, hag3⟩ := step_rvc_gpr hb2 hag2 hcaller hbase8 hs2_load 0x70 hs2_pc (by decide) (by decide)
    0x6165#16 hhw6a (by decide) i_62 (dec16_part2 m2 hb2.misa).2.2.2.1 _ 2#5 _ hexp6a hexec6a rfl
  obtain ⟨s3, hs3_eq⟩ : ∃ s3, s3 = cpuStep s2 i_62 := ⟨_, rfl⟩
  rw [← hs3_eq] at hag3
  have hs3_pc : s3.pc = e.layout.caller + 0x72#64 := by rw [hs3_eq, cpuStep, cpuPut_pc]; simp [cpuAdvance, hs2_pc, BitVec.add_assoc]
  have hs3_mem : s3.mem = sp_p.mem := by rw [hs3_eq, cpuStep, cpuPut_mem, cpuAdvance_mem, hs2_mem]
  have hs3_load : CodeLoaded a.preset e.layout s3.mem := by rw [hs3_mem]; exact hpfx.loaded
  have hs3_sp : s3.reg 2#5 = sp0 := by
    rw [hs3_eq, cpuStep, cpuPut_reg_eq _ (by decide), hs2_sp,
      show ((7#6 : BitVec 6) +++ 0#4).signExtend 64 = 112#64 from by decide]
    exact BitVec.sub_add_cancel sp0 112#64
  have hs3_reg {r : Reg} (hr2 : r ≠ 2#5) : s3.reg r = s2.reg r := by
    rw [hs3_eq, cpuStep, cpuPut_reg_ne _ 2#5 r hr2]; rfl
  have hs3_ra : s3.reg 1#5 = e.cpu.reg 1#5 := (hs3_reg (by decide)).trans hs2_ra
  have hev3 : mkEvent s2 i_62 = { pc := e.layout.caller + 0x70#64, sp := sp1, accesses := [], target := none } := by
    simp [mkEvent, instrAccesses, hs2_pc, hs2_sp]

  -- 0x72: i_64 (c.jr ra)
  have hhw6c : expectedHalfAt e.layout a.preset 0x72 = 0x8082#16 := by
    rw [staticHalf e.layout a.preset 0x72 (by decide) (by decide) (by decide)]
    cases a.preset <;> decide
  obtain ⟨mf, hsf, hbf, hagf⟩ := step_i_64 hb3 hag3 hcaller hbase8 hs3_load 0x72 hs3_pc (by decide) (by decide)
    hhw6c (by rw [hs3_ra]; exact hadm.raEven)
  obtain ⟨f, hf_eq⟩ : ∃ f, f = cpuStep s3 i_64 := ⟨_, rfl⟩
  rw [← hf_eq] at hagf
  have hf_pc : f.pc = e.cpu.reg 1#5 := by rw [hf_eq, cpuStep, hs3_ra]
  have hf_reg (r : Reg) : f.reg r = s3.reg r := by rw [hf_eq, cpuStep]; rfl
  have hf_a0 : f.reg 10#5 = 4#64 := by
    rw [hf_reg, hs3_reg (by decide), hs2_reg (by decide), hs1_a0]
  have hf_pres : ∀ r ∈ lp64dPreservedRegs, f.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr_mem
    by_cases hr2 : r = 2
    · subst hr2; rw [hf_reg, show BitVec.ofNat 5 2 = 2#5 from rfl, hs3_sp]
    · have hne := lp64d_preserved_ne hr_mem hr2
      rw [hf_reg, hs3_reg hne.2.2.1, hs2_reg hne.2.1, hs1_reg hne.2.2.2.2.2.1]
      simpa [hr2] using hpfx.pres r hr_mem
  have hf_out : ∀ q, ¬stack e q → f.mem q = m q := fun q hnq => by
    rw [hf_eq, cpuStep, hs3_mem]; exact hpfx.outside q hnq
  have hev4 : mkEvent s3 i_64 = { pc := e.layout.caller + 0x72#64, sp := sp0, accesses := [], target := none } := by
    simp [mkEvent, instrAccesses, hs3_pc, hs3_sp]
  have w4 : SailWalk e.layout m3 s3 mf f [mkEvent s3 i_64] :=
    SailWalk.last' (by rw [hs3_pc]; exact (hne 0x72 (by decide)).1) (by rw [hs3_pc]; exact (hne 0x72 (by decide)).2)
      hsf rfl hf_eq hagf
  have w3 := SailWalk.step' (by rw [hs2_pc]; exact (hne 0x70 (by decide)).1) (by rw [hs2_pc]; exact (hne 0x70 (by decide)).2)
    hs3 rfl hs3_eq hag3 w4
  have w2 := SailWalk.step' (by rw [hs1_pc]; exact (hne 0x6e (by decide)).1) (by rw [hs1_pc]; exact (hne 0x6e (by decide)).2)
    hs2 rfl hs2_eq hag2 w3
  have w1 := SailWalk.step' (by rw [hpc66]; exact (hne 0x6c (by decide)).1) (by rw [hpc66]; exact (hne 0x6c (by decide)).2)
    hs1 rfl hs1_eq hag1 w2
  have hevs : [mkEvent sp_p i_66, mkEvent s1 i_60, mkEvent s2 i_62, mkEvent s3 i_64] = ovTailEvents e.layout.caller sp0 := by
    rw [hev1, hev2, hev3, hev4]; rfl
  rw [hevs] at w1
  exact ⟨mf, f, hbf, hagf, w1, hf_pc, hf_a0, hf_pres, hf_out⟩



/-! ### Byte / Memory / Composition Helpers for Non-Overflow Path -/

private theorem addr_add_nat_eq (a k : Nat) (h : a + k < 2 ^ 64) :
    addr a + BitVec.ofNat 64 k = addr (a + k) :=
  addr_add_nat a k h

private theorem within_of_stack_off {sp0 : Addr} {bound off len : Nat}
    (hbound : bound = stackBoundVal)
    (hstk : 0x80000000 + stackBoundVal ≤ sp0.toNat ∧ sp0.toNat ≤ 0x100000000)
    (hfit : off + len ≤ 112) {p : Address}
    (hp : Within (sp0 - 112#64 + BitVec.ofNat 64 off).toNat len p) :
    sp0.toNat - bound ≤ p.toNat ∧ p.toNat < sp0.toNat := by
  have hnat := stack_add_toNat hstk off (by omega)
  unfold Within at hp; rw [hnat] at hp
  rw [hbound]; unfold stackBoundVal at *; omega

private theorem setWidth32_signExtend64 (x : BitVec 32) :
    (x.signExtend 64).setWidth 32 = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend]
  simp [hi, show i < 64 by omega]

private theorem extractLsb_append8_zero {n : Nat} (hi_b : BitVec n) (lo_b : BitVec 8) :
    (hi_b.append lo_b).extractLsb' 0 8 = lo_b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have happ : hi_b.append lo_b = hi_b ++ lo_b := rfl
  simp [BitVec.getLsbD_append, hi]

private theorem extractLsb_append8_succ {n : Nat} (hi_b : BitVec n) (lo_b : BitVec 8) (k : Nat) (hk : 1 ≤ k) :
    (hi_b.append lo_b).extractLsb' (8 * k) 8 = hi_b.extractLsb' (8 * (k - 1)) 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have happ : hi_b.append lo_b = hi_b ++ lo_b := rfl
  simp only [happ, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
  have hge : ¬(8 * k + i < 8) := by omega
  have hsub : 8 * k + i - 8 = 8 * (k - 1) + i := by omega
  simp [hge, hsub]

private theorem extractLsb_read32Mem_byte (mem : Lantern.Reference.Memory) (a : Nat)
    (hfit : Fits a 4) (j : Nat) (hj : j < 4) :
    (read32Mem mem (addr a)).extractLsb' (8 * j) 8 = mem (addr (a + j)) := by
  have ha : ∀ k < 4, addr a + BitVec.ofNat 64 k = addr (a + k) := fun k hk =>
    addr_add_nat a k (by unfold Fits at hfit; omega)
  have h32 : read32Mem mem (addr a) =
      (((mem (addr a + 3#64)).append (mem (addr a + 2#64))).append (mem (addr a + 1#64))).append
        (mem (addr a)) := rfl
  have ha0 : addr a = addr (a + 0) := by simp
  rw [h32, ha 1 (by omega), ha 2 (by omega), ha 3 (by omega), ha0]
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
  · exact extractLsb_append8_zero _ _
  · rw [extractLsb_append8_succ _ _ 1 (by omega)]; exact extractLsb_append8_zero _ _
  · rw [extractLsb_append8_succ _ _ 2 (by omega), extractLsb_append8_succ _ _ 1 (by omega)]
    exact extractLsb_append8_zero _ _
  · rw [extractLsb_append8_succ _ _ 3 (by omega), extractLsb_append8_succ _ _ 2 (by omega),
      extractLsb_append8_succ _ _ 1 (by omega)]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi]

private theorem extractLsb_ofNat64_lo_byte (m : Lantern.Reference.Memory) (a : Nat)
    (hfit : Fits a 8) (j : Nat) (hj : j < 4) :
    ((BitVec.ofNat 64 (u64At m a)).setWidth 32).extractLsb' (8 * j) 8 = m (addr (a + j)) := by
  have hbytes : ((BitVec.ofNat 64 (u64At m a)).setWidth 32).extractLsb' (8 * j) 8 =
      (BitVec.ofNat 64 (u64At m a)).extractLsb' (8 * j) 8 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth]
    simp [hi, show 8 * j + i < 32 by omega]
  rw [hbytes, ← read64Mem_eq_ofNat_u64At m a hfit]
  have ha : ∀ k < 8, addr a + BitVec.ofNat 64 k = addr (a + k) := fun k hk =>
    addr_add_nat a k (by unfold Fits at hfit; omega)
  have ha0 : addr a = addr (a + 0) := by simp
  rw [read64Mem_bytes, ha 1 (by omega), ha 2 (by omega), ha 3 (by omega),
    ha 4 (by omega), ha 5 (by omega), ha 6 (by omega), ha 7 (by omega), ha0]
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
  · exact extractLsb_append8_zero _ _
  · rw [extractLsb_append8_succ _ _ 1 (by omega)]; exact extractLsb_append8_zero _ _
  · rw [extractLsb_append8_succ _ _ 2 (by omega), extractLsb_append8_succ _ _ 1 (by omega)]
    exact extractLsb_append8_zero _ _
  · rw [extractLsb_append8_succ _ _ 3 (by omega), extractLsb_append8_succ _ _ 2 (by omega),
      extractLsb_append8_succ _ _ 1 (by omega)]
    exact extractLsb_append8_zero _ _

private theorem extractLsb_ofNat64_hi_byte (m : Lantern.Reference.Memory) (a : Nat)
    (hfit : Fits a 8) (j : Nat) (hj : j < 4) :
    (((BitVec.ofNat 64 (u64At m a) >>> 32).setWidth 32)).extractLsb' (8 * j) 8 = m (addr (a + 4 + j)) := by
  have hbytes : (((BitVec.ofNat 64 (u64At m a) >>> 32).setWidth 32)).extractLsb' (8 * j) 8 =
      (BitVec.ofNat 64 (u64At m a)).extractLsb' (8 * (4 + j)) 8 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
      hi, decide_true, Bool.true_and]
    have hlt32 : 8 * j + i < 32 := by omega
    have hlt64 : 8 * (4 + j) + i < 64 := by omega
    simp [hlt32, hlt64, show 32 + (8 * j + i) = 8 * (4 + j) + i by omega]
  rw [hbytes, ← read64Mem_eq_ofNat_u64At m a hfit]
  have ha : ∀ k < 8, addr a + BitVec.ofNat 64 k = addr (a + k) := fun k hk =>
    addr_add_nat a k (by unfold Fits at hfit; omega)
  have ha0 : addr a = addr (a + 0) := by simp
  rw [read64Mem_bytes, ha 1 (by omega), ha 2 (by omega), ha 3 (by omega),
    ha 4 (by omega), ha 5 (by omega), ha 6 (by omega), ha 7 (by omega), ha0]
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
  · rw [extractLsb_append8_succ _ _ 4 (by omega), extractLsb_append8_succ _ _ 3 (by omega),
      extractLsb_append8_succ _ _ 2 (by omega), extractLsb_append8_succ _ _ 1 (by omega)]
    exact extractLsb_append8_zero _ _
  · rw [extractLsb_append8_succ _ _ 5 (by omega), extractLsb_append8_succ _ _ 4 (by omega),
      extractLsb_append8_succ _ _ 3 (by omega), extractLsb_append8_succ _ _ 2 (by omega),
      extractLsb_append8_succ _ _ 1 (by omega)]
    exact extractLsb_append8_zero _ _
  · rw [extractLsb_append8_succ _ _ 6 (by omega), extractLsb_append8_succ _ _ 5 (by omega),
      extractLsb_append8_succ _ _ 4 (by omega), extractLsb_append8_succ _ _ 3 (by omega),
      extractLsb_append8_succ _ _ 2 (by omega), extractLsb_append8_succ _ _ 1 (by omega)]
    exact extractLsb_append8_zero _ _
  · rw [extractLsb_append8_succ _ _ 7 (by omega), extractLsb_append8_succ _ _ 6 (by omega),
      extractLsb_append8_succ _ _ 5 (by omega), extractLsb_append8_succ _ _ 4 (by omega),
      extractLsb_append8_succ _ _ 3 (by omega), extractLsb_append8_succ _ _ 2 (by omega),
      extractLsb_append8_succ _ _ 1 (by omega)]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi, show a + 4 + 3 = a + 7 by omega]

private theorem read32Mem_store32Mem_same (mem : Lantern.Reference.Memory) (a : Nat) (v : BitVec 32)
    (hfit : Fits a 4) :
    read32Mem (store32Mem mem (addr a) v) (addr a) = v := by
  have ha : ∀ k < 4, addr a + BitVec.ofNat 64 k = addr (a + k) := fun k hk =>
    addr_add_nat a k (by unfold Fits at hfit; omega)
  have hb (k : Nat) (hk : k < 4) :
      store32Mem mem (addr a) v (addr a + BitVec.ofNat 64 k) = v.extractLsb' (8 * k) 8 := by
    rw [ha k hk]; exact store32Mem_byte mem a v hfit k hk
  have b0 : store32Mem mem (addr a) v (addr a) = v.extractLsb' 0 8 := by simpa using hb 0 (by omega)
  have b1 : store32Mem mem (addr a) v (addr a + 1#64) = v.extractLsb' 8 8 := hb 1 (by omega)
  have b2 : store32Mem mem (addr a) v (addr a + 2#64) = v.extractLsb' 16 8 := hb 2 (by omega)
  have b3 : store32Mem mem (addr a) v (addr a + 3#64) = v.extractLsb' 24 8 := hb 3 (by omega)
  have h32 : ∀ m p, read32Mem m p = (((m (p + 3#64)).append (m (p + 2#64))).append (m (p + 1#64))).append (m p) :=
    fun _ _ => rfl
  rw [h32, b0, b1, b2, b3]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have happ : ∀ {n m} (x : BitVec n) (y : BitVec m), x.append y = x ++ y := fun _ _ => rfl
  simp only [happ, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  rcases (by omega : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32)) with
    h | ⟨hlo, h⟩ | ⟨hlo, h⟩ | ⟨hlo, h⟩
  · simp [h, show i < 32 by omega]
  · simp [show ¬(i < 8) by omega, show i - 8 < 8 by omega, show i < 32 by omega, show 8 + (i - 8) = i by omega]
  · simp [show ¬(i < 8) by omega, show ¬(i - 8 < 8) by omega, show i - 8 - 8 < 8 by omega,
      show i < 32 by omega, show 16 + (i - 8 - 8) = i by omega]
  · simp [show ¬(i < 8) by omega, show ¬(i - 8 < 8) by omega, show ¬(i - 8 - 8 < 8) by omega,
      show i - 8 - 8 - 8 < 8 by omega, show i < 32 by omega, show 24 + (i - 8 - 8 - 8) = i by omega]

private theorem read32Mem_congr_bytes (m1 m2 : Lantern.Reference.Memory) (a : Addr)
    (h : ∀ j < 4, m1 (a + BitVec.ofNat 64 j) = m2 (a + BitVec.ofNat 64 j)) :
    read32Mem m1 a = read32Mem m2 a := by
  have b0 : m1 a = m2 a := by simpa using h 0 (by omega)
  have b1 : m1 (a + 1#64) = m2 (a + 1#64) := h 1 (by omega)
  have b2 : m1 (a + 2#64) = m2 (a + 2#64) := h 2 (by omega)
  have b3 : m1 (a + 3#64) = m2 (a + 3#64) := h 3 (by omega)
  have h32 : ∀ m p, read32Mem m p = (((m (p + 3#64)).append (m (p + 2#64))).append (m (p + 1#64))).append (m p) :=
    fun _ _ => rfl
  rw [h32, h32, b0, b1, b2, b3]

private theorem dataBytes_append (e : Env) (write : Bool) (xs ys : List Event) :
    dataBytes e write (xs ++ ys) = dataBytes e write xs ++ dataBytes e write ys := by
  simp [dataBytes, List.flatMap_append, List.filter_append]

private theorem calls_append (e : Env) (xs ys : List Event) :
    calls e (xs ++ ys) = calls e xs ++ calls e ys := by
  simp [calls, List.filterMap_append]

private theorem dataBytes_filter_subset (e eSub : Env) (w : Bool)
    (evs : List Event)
    (hsub_stk : ∀ p, stack eSub p → stack e p)
    (hsub_img : ∀ p, image eSub p → image e p) :
    dataBytes e w evs =
      (dataBytes eSub w evs).filter fun p => !decide (stack e p) && !decide (image e p) := by
  dsimp only [dataBytes]
  rw [List.filter_filter]
  congr 1; funext p
  by_cases hs : stack e p <;> by_cases hi : image e p
  · simp [hs, hi]
  · simp only [hs, decide_true, Bool.not_true, Bool.false_and]
  · simp only [hi, decide_true, Bool.not_true, Bool.false_and, Bool.and_false]
  · have hns : ¬stack eSub p := fun h => hs (hsub_stk p h)
    have hni : ¬image eSub p := fun h => hi (hsub_img p h)
    simp [hs, hi, hns, hni]

private theorem filter_stack_range_eq_nil (e : Env) (start : Addr) (n : Nat)
    (hin : ∀ j < n, stack e (start + BitVec.ofNat 64 j)) :
    ((List.range n).map fun j => start + BitVec.ofNat 64 j).filter
        (fun p => !decide (stack e p) && !decide (image e p)) = [] := by
  rw [List.filter_eq_nil_iff]
  intro p hp
  simp only [List.mem_map, List.mem_range] at hp
  obtain ⟨j, hj, rfl⟩ := hp
  simp [hin j hj]

private theorem mem_le_foldl_max {l : List Nat} {x init : Nat} (hx : x ∈ l) :
    x ≤ l.foldl max init := by
  induction l generalizing init with
  | nil => cases hx
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hx_tl
    · have hmono : ∀ (a : Nat) (xs : List Nat), a ≤ xs.foldl max a := fun a xs => by
        induction xs generalizing a with
        | nil => exact le_refl _
        | cons y ys ihys => exact le_trans (le_max_left a y) (ihys (max a y))
      exact le_trans (le_max_right init x) (hmono (max init x) tl)
    · exact ih hx_tl

private theorem sailWalk_mix_stateAgrees {canRead : Addr → Nat → Bool}
    {mA mB : SailMachine} {sA sB : CPU} {evs : List Event}
    (hw : Lantern.RISCV64.lantern_get_randao_mix.SailWalk canRead mA sA mB sB evs) :
    StateAgrees canRead mB sB := by
  induction hw with
  | last _ _ _ hag => exact hag
  | step _ _ _ _ _ ih => exact ih

private theorem sailWalk_sha_stateAgrees {n : Nat} {b sb : Addr}
    {mA mB : SailMachine} {sA sB : CPU} {evs : List Event}
    (hw : Lantern.RISCV64.lantern_sha256_short.SailWalk n b sb mA sA mB sB evs) :
    StateAgrees ramWindowPred mB sB := by
  induction hw with
  | last _ _ _ hag => exact hag
  | step _ _ _ _ _ ih => exact ih
  | callSha _ _ _ _ ih => exact ih

private theorem calls_eq_nil_of_other {e e' : Env} {evs : List Event}
    (h : calls e' evs = []) : calls e evs = [] := by
  unfold calls at h ⊢
  induction evs with
  | nil => rfl
  | cons ev tl ih =>
    cases ht : ev.target with
    | none => simpa [ht] using ih (by simpa [ht] using h)
    | some _ => simp [ht] at h

private theorem calls_target_of_sha {e : SeedEnv} {eSha : Env}
    {p : Preset} {evs : List Event}
    (hfix : fixEnv e p)
    (hfixSha : Lantern.RISCV64.lantern_sha256_short.fixEnv eSha)
    (hcrypto : Lantern.RISCV64.lantern_sha256_short.shaAddress eSha = e.layout.crypto)
    (hcalls : ∀ c ∈ calls eSha evs, c ∈ shaShortSpec.callees) :
    calls e evs = calls eSha evs := by
  have hNames := hfix.2.1
  have hChildNames := hfixSha.2.2.2.1
  have hPlace := hfix.1
  have hShortLt : e.layout.short.toNat < e.layout.crypto.toNat := by
    have hs := hPlace.shortBeforeCaller
    have hc := hPlace.callerBeforeCrypto
    change e.shortOffset + 60 ≤ e.entryOffset at hs
    change e.entryOffset + 116 + lantern_sha256_short.shaImageSize ≤ e.textBytes at hc
    have hOff : ∀ i ≤ e.textBytes,
        (e.base + BitVec.ofNat 64 i).toNat = e.base.toNat + i := by
      intro i hi
      have hb := hPlace.ram.2
      change e.base.toNat + e.textBytes ≤ 0x100000000 at hb
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
    change (e.base + BitVec.ofNat 64 e.shortOffset).toNat <
      (e.base + BitVec.ofNat 64 (e.textBytes - lantern_sha256_short.shaImageSize)).toNat
    rw [hOff _ (by omega), hOff _ (by omega)]
    omega
  have hcm : e.layout.crypto ≠ e.layout.mix :=
    fun h => (Nat.ne_of_gt (hShortLt.trans' hPlace.mix_lt_short)) (congrArg BitVec.toNat h)
  have hcs : e.layout.crypto ≠ e.layout.short :=
    fun h => (Nat.ne_of_gt hShortLt) (congrArg BitVec.toNat h)
  induction evs with
  | nil => rfl
  | cons ev tl ih =>
    have htail : ∀ c ∈ calls eSha tl, c ∈ shaShortSpec.callees := by
      intro c hc
      apply hcalls c
      unfold calls at *
      exact List.mem_filterMap.mpr (by
        obtain ⟨v, hv, he⟩ := List.mem_filterMap.mp hc
        exact ⟨v, List.mem_cons_of_mem _ hv, he⟩)
    have hhd : ev.target.map e.calleeName = ev.target.map eSha.calleeName := by
      cases ht : ev.target with
      | none => rfl
      | some target =>
        have hmem : eSha.calleeName target ∈ calls eSha (ev :: tl) := by
          exact List.mem_filterMap.mpr ⟨ev, List.mem_cons_self, by simp [ht]⟩
        have hc := hcalls _ hmem
        change eSha.calleeName target ∈ ["crypto_sha256"] at hc
        have haddr : target = e.layout.crypto := by
          rw [hChildNames, hcrypto] at hc
          by_contra hne
          simp [hne] at hc
        subst target
        simp [hNames, hChildNames, hcrypto, hcm, hcs]
    simp only [calls, List.filterMap_cons, hhd]
    change _ = _
    have hp := ih htail
    unfold calls at hp
    rw [hp]

def preMixEvents (layout : Layout) (sp0 aDom : Addr) : List Event :=
  let base := layout.caller
  let sp1 := sp0 - 112#64
  [ { pc := base + 0x12#64, sp := sp1, accesses := [], target := none }
  , { pc := base + 0x14#64, sp := sp1, accesses := [⟨true, sp1 + 48#64, 8⟩], target := none }
  , { pc := base + 0x16#64, sp := sp1, accesses := [⟨true, sp1 + 56#64, 8⟩], target := none }
  , { pc := base + 0x18#64, sp := sp1, accesses := [⟨false, aDom, 4⟩], target := none }
  , { pc := base + 0x1c#64, sp := sp1, accesses := [⟨true, sp1, 4⟩], target := none }
  , { pc := base + 0x1e#64, sp := sp1, accesses := [⟨true, sp1 + 4#64, 4⟩], target := none }
  , { pc := base + 0x20#64, sp := sp1, accesses := [], target := none }
  , { pc := base + 0x24#64, sp := sp1, accesses := [⟨true, sp1 + 8#64, 4⟩], target := none }
  , { pc := base + 0x26#64, sp := sp1, accesses := [], target := none }
  , { pc := base + 0x28#64, sp := sp1, accesses := [], target := none }
  , { pc := base + 0x2a#64, sp := sp1, accesses := [], target := none }
  , { pc := base + 0x2e#64, sp := sp1, accesses := [], target := some layout.mix } ]

private structure PreMixState (e : SeedEnv)
    (m : Lantern.Reference.Memory) (a : Args) (s : CPU) : Prop where
  pc : s.pc = e.layout.mix
  ra : s.reg 1#5 = e.layout.caller + 0x32#64
  sp : s.reg 2#5 = e.cpu.reg 2#5 - 112#64
  a0 : s.reg 10#5 = addr a.state
  a1 : s.reg 11#5 = e.cpu.reg 2#5 - 112#64 + 48#64
  a2 : s.reg 12#5 = e.cpu.reg 2#5 - 112#64 + 64#64
  args13_17 : ∀ r ∈ ([13, 14, 15, 16, 17] : List Nat), s.reg (BitVec.ofNat 5 r) =
    if r = 13 then addr a.out else e.cpu.reg (BitVec.ofNat 5 r)
  pres : ∀ r ∈ lp64dPreservedRegs, s.reg (BitVec.ofNat 5 r) =
    if r = 2 then e.cpu.reg 2#5 - 112#64 else e.cpu.reg (BitVec.ofNat 5 r)
  loaded : CodeLoaded a.preset e.layout s.mem
  slotRa : read64Mem s.mem (e.cpu.reg 2#5 - 112#64 + 96#64) = e.cpu.reg 1#5
  slotOut : read64Mem s.mem (e.cpu.reg 2#5 - 112#64 + 56#64) = addr a.out
  slotEpoch : u64At s.mem (e.cpu.reg 2#5 - 112#64 + 48#64).toNat =
    (u64At m a.epoch + seedLookaheadOffset a.preset) % 2 ^ 64
  slotDom : ∀ j < 4, s.mem (e.cpu.reg 2#5 - 112#64 + BitVec.ofNat 64 j) = m (addr (a.domain_type + j))
  slotEpLo : ∀ j < 4, s.mem (e.cpu.reg 2#5 - 112#64 + BitVec.ofNat 64 (4 + j)) = m (addr (a.epoch + j))
  slotEpHi : ∀ j < 4, s.mem (e.cpu.reg 2#5 - 112#64 + BitVec.ofNat 64 (8 + j)) = m (addr (a.epoch + 4 + j))
  outside : ∀ q, ¬stack e q → s.mem q = m q

private theorem eval_pre_mix {e : SeedEnv}
    {m : Lantern.Reference.Memory} {a : Args} (hr : RunEnv e m a)
    {mCheck : SailMachine} {sCheck : CPU}
    (hbCheck : ScalarBoard mCheck) (hagCheck : StateAgrees ramWindowPred mCheck sCheck)
    (hPrefix : PrefixPost e m a sCheck)
    (hnoOv : u64At m a.epoch + epochsPerHistoricalVector a.preset < 2 ^ 64) :
    ∃ m11 s11, ScalarBoard m11 ∧ StateAgrees ramWindowPred m11 s11 ∧
      PreMixState e m a s11 ∧
      (∀ mf f tailEvs,
        SailWalk e.layout m11 s11 mf f tailEvs →
        SailWalk e.layout mCheck sCheck mf f
          (preMixEvents e.layout (e.cpu.reg 2#5) (addr a.domain_type) ++ tailEvs)) := by
  obtain ⟨hfix, hadm, hent⟩ := hr
  rcases hfix with ⟨hLayout, _, _, _, hPlacedEq, _, hcrEq, _, _⟩
  have hbase8 := hLayout.callerAligned
  have hcaller := hLayout.callerRAM
  have hplaced0 : RAMWindow e.base e.textBytes := hPlacedEq ▸ hadm.placed
  have hbound : e.bound = stackBoundVal := hadm.stackBound
  have hstkBounds : 0x80000000 + stackBoundVal ≤ (e.cpu.reg 2#5).toNat ∧ (e.cpu.reg 2#5).toNat ≤ 0x100000000 := by
    have h := hadm.stackRAM
    change 0x80000000 + stackBoundVal ≤ (e.cpu.reg 2).toNat ∧ (e.cpu.reg 2).toNat ≤ 0x100000000 at h
    simpa [show (2 : Reg) = 2#5 from rfl] using h
  have hspAl : (e.cpu.reg 2#5).toNat % 16 = 0 := hadm.spAligned
  let sp0 := e.cpu.reg 2#5
  let sp1 := sp0 - 112#64
  have ⟨hle112, hsp1_nat⟩ := stack_ge_bound hstkBounds
  have hne : ∀ off < codeSize, e.layout.caller + BitVec.ofNat 64 off ≠ e.layout.mix ∧
      e.layout.caller + BitVec.ofNat 64 off ≠ e.layout.short := fun _ hoff => hLayout.outsideCallees hoff
  have hNotOverflow : ¬(u64At m a.epoch + epochsPerHistoricalVector a.preset ≥ 2 ^ 64) :=
    Nat.not_le_of_lt hnoOv
  have hCheckPC : sCheck.pc = e.layout.caller + 0x12#64 := by
    simpa only [hNotOverflow, ↓reduceIte, Bool.false_eq_true] using hPrefix.pc
  have hSubBytes : expectedHalfAt e.layout a.preset 0x12 = 0x1379#16 := by
    rw [staticHalf e.layout a.preset 0x12 (by decide) (by decide) (by decide)]
    cases a.preset <;> decide
  have hSubExpand : (executeSupported iSubtract).run (setNextPC mCheck (cpuAdvance sCheck 2).pc) =
      .ok (.ExecuteAs (.Make_instruction_I
        (.ITYPE (0xffe#12, .Regidx 6#5, .Regidx 6#5, .ADDI))))
        (setNextPC mCheck (cpuAdvance sCheck 2).pc) := rfl
  have hSubExec : (executeSupported (.Make_instruction_I
      (.ITYPE (0xffe#12, .Regidx 6#5, .Regidx 6#5, .ADDI)))).run
        (setNextPC mCheck (cpuAdvance sCheck 2).pc) = .ok (.Retire_Success ())
          (writeGpr (setNextPC mCheck (cpuAdvance sCheck 2).pc) 6#5
            (sCheck.reg 6#5 + (0x3e#6 : BitVec 6).signExtend 64)) := by
    exact exec_ITYPE _ sCheck (hagCheck.regs.next _) 0xffe#12 6#5 6#5 .ADDI
  obtain ⟨mp, hSubStep, hb, hag⟩ := step_rvc_gpr hbCheck hagCheck hcaller hbase8 hPrefix.loaded
    0x12 hCheckPC (by decide) (by decide) 0x1379#16 hSubBytes (by decide) iSubtract
    (dec16_part1 mCheck hbCheck.misa).2.2.2.1 _ 6#5 _ hSubExpand hSubExec rfl
  let sp_p := cpuStep sCheck iSubtract
  change StateAgrees ramWindowPred mp sp_p at hag
  have hpc12 : sp_p.pc = e.layout.caller + 0x14#64 := by
    simp [sp_p, cpuStep, cpuPut_pc, cpuAdvance, hCheckPC, BitVec.add_assoc]
  have hSubRegs {r : Reg} (h : r ≠ 6#5) : sp_p.reg r = sCheck.reg r := by
    exact cpuPut_reg_ne (cpuAdvance sCheck 2) 6#5 r h _
  have hSubMem : sp_p.mem = sCheck.mem := rfl
  have hSubT1 : sp_p.reg 6#5 = BitVec.ofNat 64 (u64At m a.epoch + seedLookaheadOffset a.preset) := by
    dsimp only [sp_p, iSubtract, cpuStep]
    rw [cpuPut_reg_eq _ (by decide)]
    have ht : sCheck.reg 6#5 = BitVec.ofNat 64 (u64At m a.epoch + epochsPerHistoricalVector a.preset) :=
      hPrefix.t1
    rw [ht, show ((0x3e#6 : BitVec 6).signExtend 64) = -2#64 by decide, ← BitVec.sub_eq_add_neg,
      BitVec.ofNat_sub_ofNat_of_le _ 2 (by decide) (by
        have hVec : 2 ≤ epochsPerHistoricalVector a.preset := by cases a.preset <;> decide
        omega)]
    congr 1
    unfold seedLookaheadOffset
    have hVec : 2 ≤ epochsPerHistoricalVector a.preset := by cases a.preset <;> decide
    omega
  have hpfx : PrefixPost e m a sp_p true :=
    { pc := by simpa only [hNotOverflow, ↓reduceIte] using hpc12
      ra := (hSubRegs (by decide)).trans hPrefix.ra
      sp := (hSubRegs (by decide)).trans hPrefix.sp
      t0 := (hSubRegs (by decide)).trans hPrefix.t0
      t1 := hSubT1
      a0 := (hSubRegs (by decide)).trans hPrefix.a0
      a1 := (hSubRegs (by decide)).trans hPrefix.a1
      a2 := (hSubRegs (by decide)).trans hPrefix.a2
      a3 := (hSubRegs (by decide)).trans hPrefix.a3
      rest14_17 := fun r hr => by
        have h : BitVec.ofNat 5 r ≠ 6#5 := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl <;> decide
        rw [hSubRegs h]
        exact hPrefix.rest14_17 r hr
      pres := fun r hr => by
        have hne6 : BitVec.ofNat 5 r ≠ 6#5 := by
          by_cases h : r = 2
          · subst r; decide
          · exact (lp64d_preserved_ne hr h).2.2.2.2.1
        rw [hSubRegs hne6]
        exact hPrefix.pres r hr
      loaded := by rw [hSubMem]; exact hPrefix.loaded
      slotRa := by rw [hSubMem]; exact hPrefix.slotRa
      outside := fun q hq => by rw [hSubMem]; exact hPrefix.outside q hq }
  have hSubEvent : mkEvent sCheck iSubtract =
      { pc := e.layout.caller + 0x12#64, sp := sp1, accesses := [], target := none } := by
    simp [mkEvent, instrAccesses, hCheckPC, hPrefix.sp]; rfl
  have hstkOff : ∀ off, off < 112 → stack e (sp1 + BitVec.ofNat 64 off) := fun off hoff => by
    unfold stack; rw [hbound, show (2 : Reg) = 2#5 from rfl]
    change sp0.toNat - stackBoundVal ≤ (sp1 + BitVec.ofNat 64 off).toNat ∧
      (sp1 + BitVec.ofNat 64 off).toNat < sp0.toNat
    dsimp only [sp1, sp0] at *
    rw [stack_add_toNat hstkBounds off (by omega)]
    unfold stackBoundVal at *; omega
  have hmem_off : ∀ (mem : Lantern.Reference.Memory) (off1 off2 len : Nat),
      off1 + len ≤ 112 → off2 < 112 → (off2 < off1 ∨ off1 + len ≤ off2) →
      (len = 8 → ∀ v : Addr, store64Mem mem (sp1 + BitVec.ofNat 64 off1) v (sp1 + BitVec.ofNat 64 off2) =
        mem (sp1 + BitVec.ofNat 64 off2)) := by
    intro mem off1 off2 len h1 h2 hdisj _hlen v
    let a1 := sp1 + BitVec.ofNat 64 off1
    let a2 := sp1 + BitVec.ofNat 64 off2
    have ha1 : a1.toNat = sp0.toNat - 112 + off1 := stack_add_toNat hstkBounds off1 (by omega)
    have ha2 : a2.toNat = sp0.toNat - 112 + off2 := stack_add_toNat hstkBounds off2 (by omega)
    have hfit1 : Fits a1.toNat 8 := by unfold Fits; rw [ha1]; unfold stackBoundVal at hstkBounds; omega
    have ha1_eq : addr a1.toNat = a1 := by
      apply BitVec.eq_of_toNat_eq; unfold addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt a1.isLt]
    have hnw : ¬Within a1.toNat 8 a2 := by unfold Within; rw [ha1, ha2]; omega
    change store64Mem mem a1 v a2 = mem a2
    rw [← ha1_eq]; exact store64Mem_outside mem a1.toNat v hfit1 a2 hnw

  -- 0x14: i_12 (c.sdsp t1, 48(sp))
  have hhw12 : expectedHalfAt e.layout a.preset 0x14 = 0xf81a#16 := by
    rw [staticHalf e.layout a.preset 0x14 (by decide) (by decide) (by decide)]
    cases a.preset <;> decide
  have hwin48 : RAMWindow (sp_p.reg 2#5 + (6#6 +++ 0#3).zeroExtend 64) 8 := by
    rw [hpfx.sp, show (6#6 +++ 0#3 : BitVec 9).zeroExtend 64 = 48#64 from by decide]
    exact stack_win_of_sub hstkBounds 48 8 (by omega)
  have hal48 : (sp_p.reg 2#5 + (6#6 +++ 0#3).zeroExtend 64).toNat % 8 = 0 := by
    rw [hpfx.sp, show (6#6 +++ 0#3 : BitVec 9).zeroExtend 64 = 48#64 from by decide]
    exact stack_align8_of_sub hstkBounds hspAl 48 (by omega) (by decide)
  obtain ⟨m1, hs1, hb1, hag1⟩ := step_rvc_sdsp hb hag hcaller hbase8 hpfx.loaded 0x14 hpc12 (by decide) (by decide)
    0xf81a#16 hhw12 (by decide) 6#6 6#5 (dec16_part1 mp hb.misa).2.2.2.2.2.1 hwin48 hal48
  obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = cpuStep sp_p i_12 := ⟨_, rfl⟩
  rw [← hs1_eq] at hag1
  have hs1_pc : s1.pc = e.layout.caller + 0x16#64 := by rw [hs1_eq, cpuStep]; simp [cpuAdvance, hpc12, BitVec.add_assoc]
  have hs1_reg (r : Reg) : s1.reg r = sp_p.reg r := by rw [hs1_eq, cpuStep]; rfl
  have hs1_mem : s1.mem = store64Mem sp_p.mem (sp1 + 48#64) (BitVec.ofNat 64 (u64At m a.epoch + seedLookaheadOffset a.preset)) := by
    rw [hs1_eq, cpuStep, hpfx.sp, hSubT1, show (6#6 +++ 0#3 : BitVec 9).zeroExtend 64 = 48#64 from by decide]
  have hs1_load : CodeLoaded a.preset e.layout s1.mem := by
    rw [hs1_mem]; exact codeLoaded_store64_stack hLayout hbound hadm.stackApart hpfx.loaded hstkBounds 48 (by omega) _
  have hs1_slot48 : u64At s1.mem (sp1 + 48#64).toNat = (u64At m a.epoch + seedLookaheadOffset a.preset) % 2 ^ 64 := by
    have hfit48 : Fits (sp1 + 48#64).toNat 8 := by
      unfold Fits; rw [stack_add_toNat hstkBounds 48 (by omega)]; unfold stackBoundVal at hstkBounds; omega
    have had48 : addr (sp1 + 48#64).toNat = sp1 + 48#64 := by
      apply BitVec.eq_of_toNat_eq; unfold addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (sp1 + 48#64).isLt]
    rw [hs1_mem]; nth_rw 1 [← had48]; rw [u64At_store64Mem _ _ _ hfit48, BitVec.toNat_ofNat]
  have hs1_slotRa : read64Mem s1.mem (sp1 + 96#64) = e.cpu.reg 1#5 := by
    rw [hs1_mem, read64Mem_store64Mem_disjoint _ _ 48 96 (by omega) (by omega) (by omega) hle112 hstkBounds.2]
    exact hpfx.slotRa
  have hs1_out : ∀ q, ¬stack e q → s1.mem q = m q := fun q hnq => by
    rw [hs1_mem, store64Mem_outside_stack hbound hstkBounds 48 (by omega) _ q hnq]; exact hpfx.outside q hnq
  have hev1 : mkEvent sp_p i_12 = { pc := e.layout.caller + 0x14#64, sp := sp1, accesses := [⟨true, sp1 + 48#64, 8⟩], target := none } := by
    simp [mkEvent, instrAccesses, hpc12, hpfx.sp, sp1, sp0]

  -- 0x16: i_14 (c.sdsp a3, 56(sp))
  have hhw14 : expectedHalfAt e.layout a.preset 0x16 = 0xfc36#16 := by
    rw [staticHalf e.layout a.preset 0x16 (by decide) (by decide) (by decide)]
    cases a.preset <;> decide
  have hwin56 : RAMWindow (s1.reg 2#5 + (7#6 +++ 0#3).zeroExtend 64) 8 := by
    rw [hs1_reg, hpfx.sp, show (7#6 +++ 0#3 : BitVec 9).zeroExtend 64 = 56#64 from by decide]
    exact stack_win_of_sub hstkBounds 56 8 (by omega)
  have hal56 : (s1.reg 2#5 + (7#6 +++ 0#3).zeroExtend 64).toNat % 8 = 0 := by
    rw [hs1_reg, hpfx.sp, show (7#6 +++ 0#3 : BitVec 9).zeroExtend 64 = 56#64 from by decide]
    exact stack_align8_of_sub hstkBounds hspAl 56 (by omega) (by decide)
  obtain ⟨m2, hs2, hb2, hag2⟩ := step_rvc_sdsp hb1 hag1 hcaller hbase8 hs1_load 0x16 hs1_pc (by decide) (by decide)
    0xfc36#16 hhw14 (by decide) 7#6 13#5 (dec16_part1 m1 hb1.misa).2.2.2.2.2.2.1 hwin56 hal56
  obtain ⟨s2, hs2_eq⟩ : ∃ s2, s2 = cpuStep s1 i_14 := ⟨_, rfl⟩
  rw [← hs2_eq] at hag2
  have hs2_pc : s2.pc = e.layout.caller + 0x18#64 := by rw [hs2_eq, cpuStep]; simp [cpuAdvance, hs1_pc, BitVec.add_assoc]
  have hs2_reg (r : Reg) : s2.reg r = s1.reg r := by rw [hs2_eq, cpuStep]; rfl
  have hs2_mem : s2.mem = store64Mem s1.mem (sp1 + 56#64) (addr a.out) := by
    rw [hs2_eq, cpuStep, hs1_reg, hs1_reg, hpfx.sp, hpfx.a3,
      show (7#6 +++ 0#3 : BitVec 9).zeroExtend 64 = 56#64 from by decide]
  have hs2_load : CodeLoaded a.preset e.layout s2.mem := by
    rw [hs2_mem]; exact codeLoaded_store64_stack hLayout hbound hadm.stackApart hs1_load hstkBounds 56 (by omega) _
  have hs2_slotOut : read64Mem s2.mem (sp1 + 56#64) = addr a.out := by
    have hfit56 : Fits (sp1 + 56#64).toNat 8 := by
      unfold Fits; rw [stack_add_toNat hstkBounds 56 (by omega)]; unfold stackBoundVal at hstkBounds; omega
    have had56 : addr (sp1 + 56#64).toNat = sp1 + 56#64 := by
      apply BitVec.eq_of_toNat_eq; unfold addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (sp1 + 56#64).isLt]
    rw [hs2_mem, ← had56]; exact read64Mem_store64Mem_same s1.mem _ _ hfit56
  have hs2_slot48 : u64At s2.mem (sp1 + 48#64).toNat = (u64At m a.epoch + seedLookaheadOffset a.preset) % 2 ^ 64 := by
    have h48 : read64Mem s2.mem (sp1 + 48#64) = read64Mem s1.mem (sp1 + 48#64) := by
      rw [hs2_mem, read64Mem_store64Mem_disjoint _ _ 56 48 (by omega) (by omega) (by omega) hle112 hstkBounds.2]
    have hfit48 : Fits (sp1 + 48#64).toNat 8 := by
      unfold Fits; rw [stack_add_toNat hstkBounds 48 (by omega)]; unfold stackBoundVal at hstkBounds; omega
    have had48 : addr (sp1 + 48#64).toNat = sp1 + 48#64 := by
      apply BitVec.eq_of_toNat_eq; unfold addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (sp1 + 48#64).isLt]
    have hc := congrArg BitVec.toNat h48
    rw [← had48, read64Mem_eq_ofNat_u64At s2.mem _ hfit48, read64Mem_eq_ofNat_u64At s1.mem _ hfit48,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u64At_lt s2.mem _),
      Nat.mod_eq_of_lt (u64At_lt s1.mem _)] at hc
    rw [hc, hs1_slot48]
  have hs2_slotRa : read64Mem s2.mem (sp1 + 96#64) = e.cpu.reg 1#5 := by
    rw [hs2_mem, read64Mem_store64Mem_disjoint _ _ 56 96 (by omega) (by omega) (by omega) hle112 hstkBounds.2]
    exact hs1_slotRa
  have hs2_out : ∀ q, ¬stack e q → s2.mem q = m q := fun q hnq => by
    rw [hs2_mem, store64Mem_outside_stack hbound hstkBounds 56 (by omega) _ q hnq]; exact hs1_out q hnq
  have hev2 : mkEvent s1 i_14 = { pc := e.layout.caller + 0x16#64, sp := sp1, accesses := [⟨true, sp1 + 56#64, 8⟩], target := none } := by
    simp [mkEvent, instrAccesses, hs1_pc, hs1_reg, hpfx.sp, sp1, sp0]

  -- 0x18: i_16 (lw t1, 0(a2))
  have hw16 : expectedWordAt e.layout a.preset 0x18 = 0x00062303#32 := by
    rw [staticWord e.layout a.preset 0x18 (by decide) (by decide) (by decide)]
    cases a.preset <;> decide
  have hnr16 : isRVC (expectedHalfAt e.layout a.preset 0x18) = false := by
    rw [staticHalf e.layout a.preset 0x18 (by decide) (by decide) (by decide)]
    cases a.preset <;> decide
  have ⟨_, _, _, hEFits, hDAlign, hDFits, _⟩ := hent
  have hDWin : RAMWindow (addr a.domain_type) 4 := ramWindow_4_of_pointwise a.domain_type hDFits fun j hj => by
    have hr_dom : spec.readable m a (addr a.domain_type + BitVec.ofNat 64 j) :=
      Or.inr (Or.inr (by simpa only [Nat.add_zero] using addr_within_sub4 hDFits (off := 0) (by omega) hj))
    exact hcrEq ▸ hadm.readPerm _ hr_dom
  have hDSpan : canReadSpan ramWindowPred (addr a.domain_type) 4 = true := canReadSpan_of_ramWindow _ 4 hDWin
  have hs2_a2 : s2.reg 12#5 = addr a.domain_type := by rw [hs2_reg, hs1_reg, hpfx.a2]
  have hs2_t1_exec : (executeSupported i_16).run (setNextPC m2 (cpuAdvance s2 4).pc) =
      .ok (.Retire_Success ())
        (writeGpr (setNextPC m2 (cpuAdvance s2 4).pc) 6#5 ((read32Mem s2.mem (s2.reg 12#5 + (0#12 : BitVec 12).signExtend 64)).signExtend 64)) := by
    have halD : (s2.reg 12#5 + (0#12 : BitVec 12).signExtend 64).toNat % 4 = 0 := by
      rw [hs2_a2, show (0#12 : BitVec 12).signExtend 64 = 0#64 from by decide, BitVec.add_zero,
        addr_toNat_eq (by unfold Fits at hDFits; omega)]
      exact hDAlign
    have hwinD' : RAMWindow (s2.reg 12#5 + (0#12 : BitVec 12).signExtend 64) 4 := by
      rw [hs2_a2, show (0#12 : BitVec 12).signExtend 64 = 0#64 from by decide, BitVec.add_zero]; exact hDWin
    have hspanD' : canReadSpan ramWindowPred (s2.reg 12#5 + (0#12 : BitVec 12).signExtend 64) 4 = true := by
      rw [hs2_a2, show (0#12 : BitVec 12).signExtend 64 = 0#64 from by decide, BitVec.add_zero]; exact hDSpan
    exact execute_LOAD4_RAM (setNextPC m2 (cpuAdvance s2 4).pc) s2 12#5 6#5 0#12
      (hb2.of_system (SystemRegistersAgree.setNextPC m2 _)) (hag2.regs.next _)
      (hag2.ram.of_mem_eq rfl) hwinD' halD hspanD'
  obtain ⟨m3, hs3, hb3, hag3⟩ := step_base_gpr hb2 hag2 hcaller hbase8 hs2_load 0x18 hs2_pc (by decide) (by decide)
    0x00062303#32 hw16 hnr16 i_16 (dec32_16 m2 hb2.privilege hb2.security) 6#5 _ hs2_t1_exec rfl
  obtain ⟨s3, hs3_eq⟩ : ∃ s3, s3 = cpuStep s2 i_16 := ⟨_, rfl⟩
  rw [← hs3_eq] at hag3
  have hs3_pc : s3.pc = e.layout.caller + 0x1c#64 := by rw [hs3_eq, cpuStep, cpuPut_pc]; simp [cpuAdvance, hs2_pc, BitVec.add_assoc]
  have hs3_mem : s3.mem = s2.mem := by rw [hs3_eq, cpuStep, cpuPut_mem, cpuAdvance_mem]
  have hs3_load : CodeLoaded a.preset e.layout s3.mem := by rw [hs3_mem]; exact hs2_load
  have hs3_t1 : s3.reg 6#5 = (read32Mem m (addr a.domain_type)).signExtend 64 := by
    rw [hs3_eq, cpuStep, cpuPut_reg_eq _ (by decide), hs2_a2, show (0#12 : BitVec 12).signExtend 64 = 0#64 from by decide, BitVec.add_zero]
    apply congrArg (fun v : BitVec 32 => v.signExtend 64)
    apply read32Mem_congr_bytes; intro j hj
    apply hs2_out; intro hst
    have hr_dom : spec.readable m a (addr a.domain_type + BitVec.ofNat 64 j) :=
      Or.inr (Or.inr (by simpa only [Nat.add_zero] using addr_within_sub4 hDFits (off := 0) (by omega) hj))
    exact (hadm.stackApart _ hst).2.1 hr_dom
  have hs3_reg {r : Reg} (hr6 : r ≠ 6#5) : s3.reg r = s2.reg r := by
    rw [hs3_eq, cpuStep, cpuPut_reg_ne _ 6#5 r hr6]; rfl
  have hev3 : mkEvent s2 i_16 = { pc := e.layout.caller + 0x18#64, sp := sp1, accesses := [⟨false, addr a.domain_type, 4⟩], target := none } := by
    simp [mkEvent, instrAccesses, hs2_pc, hs2_a2, hs2_reg, hs1_reg, hpfx.sp, sp1, sp0,
      show (0#12 : BitVec 12).signExtend 64 = 0#64 from by decide, BitVec.add_zero]

  -- 0x1c: i_1a (c.swsp t1, 0(sp))
  have hhw1a : expectedHalfAt e.layout a.preset 0x1c = 0xc01a#16 := by
    rw [staticHalf e.layout a.preset 0x1c (by decide) (by decide) (by decide)]
    cases a.preset <;> decide
  have hwin0 : RAMWindow (s3.reg 2#5 + (0#6 +++ 0#2).zeroExtend 64) 4 := by
    rw [hs3_reg (by decide), hs2_reg, hs1_reg, hpfx.sp, show (0#6 +++ 0#2 : BitVec 8).zeroExtend 64 = 0#64 from by decide]
    exact stack_win_of_sub hstkBounds 0 4 (by omega)
  have hal0 : (s3.reg 2#5 + (0#6 +++ 0#2).zeroExtend 64).toNat % 4 = 0 := by
    rw [hs3_reg (by decide), hs2_reg, hs1_reg, hpfx.sp, show (0#6 +++ 0#2 : BitVec 8).zeroExtend 64 = 0#64 from by decide]
    exact stack_align4_of_sub hstkBounds hspAl 0 (by omega) (by decide)
  obtain ⟨m4, hs4, hb4, hag4⟩ := step_rvc_swsp hb3 hag3 hcaller hbase8 hs3_load 0x1c hs3_pc (by decide) (by decide)
    0xc01a#16 hhw1a (by decide) 0#6 6#5 (dec16_part1 m3 hb3.misa).2.2.2.2.2.2.2.1 hwin0 hal0
  obtain ⟨s4, hs4_eq⟩ : ∃ s4, s4 = cpuStep s3 i_1a := ⟨_, rfl⟩
  rw [← hs4_eq] at hag4
  have hs4_pc : s4.pc = e.layout.caller + 0x1e#64 := by rw [hs4_eq, cpuStep]; simp [cpuAdvance, hs3_pc, BitVec.add_assoc]
  have hs4_reg (r : Reg) : s4.reg r = s3.reg r := by rw [hs4_eq, cpuStep]; rfl
  have hs4_mem : s4.mem = store32Mem s2.mem sp1 (read32Mem m (addr a.domain_type)) := by
    rw [hs4_eq, cpuStep, hs3_mem, hs3_reg (by decide), hs2_reg, hs1_reg, hpfx.sp, hs3_t1,
      setWidth32_signExtend64, show (0#6 +++ 0#2 : BitVec 8).zeroExtend 64 = 0#64 from by decide, BitVec.add_zero]
  have hs4_load : CodeLoaded a.preset e.layout s4.mem := by
    rw [hs4_mem]; simpa only [BitVec.add_zero] using codeLoaded_store32_stack hLayout hbound hadm.stackApart hs2_load hstkBounds 0 (by omega) _
  have hs4_slotDom : ∀ j < 4, s4.mem (sp1 + BitVec.ofNat 64 j) = m (addr (a.domain_type + j)) := fun j hj => by
    have hsp1_fit : Fits sp1.toNat 4 := by
      unfold Fits; rw [hsp1_nat]; unfold stackBoundVal at hstkBounds; omega
    have hsp1_eq : addr sp1.toNat = sp1 := by
      apply BitVec.eq_of_toNat_eq; unfold addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt sp1.isLt]
    have hsp1_j : sp1 + BitVec.ofNat 64 j = addr (sp1.toNat + j) := by
      rw [← addr_add_nat sp1.toNat j (by unfold Fits at hsp1_fit; omega), hsp1_eq]
    rw [hs4_mem, hsp1_j]; nth_rw 1 [← hsp1_eq]
    rw [store32Mem_byte _ _ _ hsp1_fit j hj, extractLsb_read32Mem_byte m a.domain_type hDFits j hj]
  have hs4_out : ∀ q, ¬stack e q → s4.mem q = m q := fun q hnq => by
    rw [hs4_mem]
    simpa only [BitVec.add_zero] using (store32Mem_outside_stack hbound hstkBounds 0 (by omega) _ q hnq).trans (hs2_out q hnq)
  have hev4 : mkEvent s3 i_1a = { pc := e.layout.caller + 0x1c#64, sp := sp1, accesses := [⟨true, sp1, 4⟩], target := none } := by
    simp [mkEvent, instrAccesses, hs3_pc, hs3_reg (r := 2#5) (by decide), hs2_reg, hs1_reg, hpfx.sp, sp1, sp0]

  -- 0x1e: i_1c (c.swsp t0, 4(sp))
  have hhw1c : expectedHalfAt e.layout a.preset 0x1e = 0xc216#16 := by
    rw [staticHalf e.layout a.preset 0x1e (by decide) (by decide) (by decide)]
    cases a.preset <;> decide
  have hwin4 : RAMWindow (s4.reg 2#5 + (1#6 +++ 0#2).zeroExtend 64) 4 := by
    rw [hs4_reg, hs3_reg (by decide), hs2_reg, hs1_reg, hpfx.sp, show (1#6 +++ 0#2 : BitVec 8).zeroExtend 64 = 4#64 from by decide]
    exact stack_win_of_sub hstkBounds 4 4 (by omega)
  have hal4 : (s4.reg 2#5 + (1#6 +++ 0#2).zeroExtend 64).toNat % 4 = 0 := by
    rw [hs4_reg, hs3_reg (by decide), hs2_reg, hs1_reg, hpfx.sp, show (1#6 +++ 0#2 : BitVec 8).zeroExtend 64 = 4#64 from by decide]
    exact stack_align4_of_sub hstkBounds hspAl 4 (by omega) (by decide)
  obtain ⟨m5, hs5, hb5, hag5⟩ := step_rvc_swsp hb4 hag4 hcaller hbase8 hs4_load 0x1e hs4_pc (by decide) (by decide)
    0xc216#16 hhw1c (by decide) 1#6 5#5 (dec16_part1 m4 hb4.misa).2.2.2.2.2.2.2.2.1 hwin4 hal4
  obtain ⟨s5, hs5_eq⟩ : ∃ s5, s5 = cpuStep s4 i_1c := ⟨_, rfl⟩
  rw [← hs5_eq] at hag5
  have hs5_pc : s5.pc = e.layout.caller + 0x20#64 := by rw [hs5_eq, cpuStep]; simp [cpuAdvance, hs4_pc, BitVec.add_assoc]
  have hs5_reg (r : Reg) : s5.reg r = s4.reg r := by rw [hs5_eq, cpuStep]; rfl
  have hs5_t0 : s5.reg 5#5 = BitVec.ofNat 64 (u64At m a.epoch) := by
    rw [hs5_reg, hs4_reg, hs3_reg (by decide), hs2_reg, hs1_reg, hpfx.t0]
  have hs5_mem : s5.mem = store32Mem s4.mem (sp1 + 4#64) ((BitVec.ofNat 64 (u64At m a.epoch)).setWidth 32) := by
    rw [hs5_eq, cpuStep, hs4_reg, hs4_reg, hs3_reg (r := 2#5) (by decide), hs2_reg, hs1_reg, hpfx.sp,
      hs3_reg (r := 5#5) (by decide), hs2_reg, hs1_reg, hpfx.t0,
      show (1#6 +++ 0#2 : BitVec 8).zeroExtend 64 = 4#64 from by decide]
  have hs5_load : CodeLoaded a.preset e.layout s5.mem := by
    rw [hs5_mem]; exact codeLoaded_store32_stack hLayout hbound hadm.stackApart hs4_load hstkBounds 4 (by omega) _
  have hs5_slotEpLo : ∀ j < 4, s5.mem (sp1 + BitVec.ofNat 64 (4 + j)) = m (addr (a.epoch + j)) := fun j hj => by
    have hsp4_nat : (sp1 + 4#64).toNat = sp0.toNat - 112 + 4 := stack_add_toNat hstkBounds 4 (by omega)
    have hsp4_fit : Fits (sp1 + 4#64).toNat 4 := by unfold Fits; rw [hsp4_nat]; unfold stackBoundVal at hstkBounds; omega
    have hsp4_eq : addr (sp1 + 4#64).toNat = sp1 + 4#64 := by
      apply BitVec.eq_of_toNat_eq; unfold addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (sp1 + 4#64).isLt]
    have hsp4_j : sp1 + BitVec.ofNat 64 (4 + j) = addr ((sp1 + 4#64).toNat + j) := by
      rw [← bv_ofNat_add 4 j, ← BitVec.add_assoc, show BitVec.ofNat 64 4 = 4#64 from rfl]
      nth_rw 1 [← hsp4_eq]
      rw [addr_add_nat _ j (by unfold Fits at hsp4_fit; omega)]
    rw [hs5_mem, hsp4_j]; nth_rw 1 [← hsp4_eq]
    rw [store32Mem_byte _ _ _ hsp4_fit j hj, extractLsb_ofNat64_lo_byte m a.epoch hEFits j hj]
  have hs5_out : ∀ q, ¬stack e q → s5.mem q = m q := fun q hnq => by
    rw [hs5_mem]; exact (store32Mem_outside_stack hbound hstkBounds 4 (by omega) _ q hnq).trans (hs4_out q hnq)
  have hev5 : mkEvent s4 i_1c = { pc := e.layout.caller + 0x1e#64, sp := sp1, accesses := [⟨true, sp1 + 4#64, 4⟩], target := none } := by
    simp [mkEvent, instrAccesses, hs4_pc, hs4_reg, hs3_reg (r := 2#5) (by decide), hs2_reg, hs1_reg, hpfx.sp, sp1, sp0]

  -- 0x20: i_1e (srli t0, t0, 32)
  have hw1e : expectedWordAt e.layout a.preset 0x20 = 0x0202d293#32 := by
    rw [staticWord e.layout a.preset 0x20 (by decide) (by decide) (by decide)]
    cases a.preset <;> decide
  have hnr1e : isRVC (expectedHalfAt e.layout a.preset 0x20) = false := by
    rw [staticHalf e.layout a.preset 0x20 (by decide) (by decide) (by decide)]
    cases a.preset <;> decide
  have hexec1e := exec_SHIFTIOP (setNextPC m5 (cpuAdvance s5 4).pc) s5 (hag5.regs.next _) 32#6 5#5 5#5 .SRLI
  obtain ⟨m6, hs6, hb6, hag6⟩ := step_base_gpr hb5 hag5 hcaller hbase8 hs5_load 0x20 hs5_pc (by decide) (by decide)
    0x0202d293#32 hw1e hnr1e i_1e (dec32_1e m5 hb5.privilege hb5.security) 5#5 _ hexec1e rfl
  obtain ⟨s6, hs6_eq⟩ : ∃ s6, s6 = cpuStep s5 i_1e := ⟨_, rfl⟩
  rw [← hs6_eq] at hag6
  have hs6_pc : s6.pc = e.layout.caller + 0x24#64 := by rw [hs6_eq, cpuStep, cpuPut_pc]; simp [cpuAdvance, hs5_pc, BitVec.add_assoc]
  have hs6_mem : s6.mem = s5.mem := by rw [hs6_eq, cpuStep, cpuPut_mem, cpuAdvance_mem]
  have hs6_load : CodeLoaded a.preset e.layout s6.mem := by rw [hs6_mem]; exact hs5_load
  have hs6_t0 : s6.reg 5#5 = BitVec.ofNat 64 (u64At m a.epoch) >>> 32 := by
    rw [hs6_eq, cpuStep, cpuPut_reg_eq _ (by decide), hs5_t0]; rfl
  have hs6_reg {r : Reg} (hr5 : r ≠ 5#5) : s6.reg r = s5.reg r := by
    rw [hs6_eq, cpuStep, cpuPut_reg_ne _ 5#5 r hr5]; rfl
  have hev6 : mkEvent s5 i_1e = { pc := e.layout.caller + 0x20#64, sp := sp1, accesses := [], target := none } := by
    simp [mkEvent, instrAccesses, hs5_pc, hs5_reg, hs4_reg, hs3_reg (r := 2#5) (by decide), hs2_reg, hs1_reg, hpfx.sp, sp1, sp0]

  -- 0x24: i_22 (c.swsp t0, 8(sp))
  have hhw22 : expectedHalfAt e.layout a.preset 0x24 = 0xc416#16 := by
    rw [staticHalf e.layout a.preset 0x24 (by decide) (by decide) (by decide)]
    cases a.preset <;> decide
  have hwin8 : RAMWindow (s6.reg 2#5 + (2#6 +++ 0#2).zeroExtend 64) 4 := by
    rw [hs6_reg (by decide), hs5_reg, hs4_reg, hs3_reg (by decide), hs2_reg, hs1_reg, hpfx.sp,
      show (2#6 +++ 0#2 : BitVec 8).zeroExtend 64 = 8#64 from by decide]
    exact stack_win_of_sub hstkBounds 8 4 (by omega)
  have hal8 : (s6.reg 2#5 + (2#6 +++ 0#2).zeroExtend 64).toNat % 4 = 0 := by
    rw [hs6_reg (by decide), hs5_reg, hs4_reg, hs3_reg (by decide), hs2_reg, hs1_reg, hpfx.sp,
      show (2#6 +++ 0#2 : BitVec 8).zeroExtend 64 = 8#64 from by decide]
    exact stack_align4_of_sub hstkBounds hspAl 8 (by omega) (by decide)
  obtain ⟨m7, hs7, hb7, hag7⟩ := step_rvc_swsp hb6 hag6 hcaller hbase8 hs6_load 0x24 hs6_pc (by decide) (by decide)
    0xc416#16 hhw22 (by decide) 2#6 5#5 (dec16_part1 m6 hb6.misa).2.2.2.2.2.2.2.2.2.1 hwin8 hal8
  obtain ⟨s7, hs7_eq⟩ : ∃ s7, s7 = cpuStep s6 i_22 := ⟨_, rfl⟩
  rw [← hs7_eq] at hag7
  have hs7_pc : s7.pc = e.layout.caller + 0x26#64 := by rw [hs7_eq, cpuStep]; simp [cpuAdvance, hs6_pc, BitVec.add_assoc]
  have hs7_reg (r : Reg) : s7.reg r = s6.reg r := by rw [hs7_eq, cpuStep]; rfl
  have hs7_mem : s7.mem = store32Mem s5.mem (sp1 + 8#64) ((BitVec.ofNat 64 (u64At m a.epoch) >>> 32).setWidth 32) := by
    rw [hs7_eq, cpuStep, hs6_mem, hs6_reg (by decide), hs5_reg, hs4_reg, hs3_reg (by decide), hs2_reg, hs1_reg, hpfx.sp,
      hs6_t0, show (2#6 +++ 0#2 : BitVec 8).zeroExtend 64 = 8#64 from by decide]
  have hs7_load : CodeLoaded a.preset e.layout s7.mem := by
    rw [hs7_mem]; exact codeLoaded_store32_stack hLayout hbound hadm.stackApart hs5_load hstkBounds 8 (by omega) _
  have hs7_slotEpHi : ∀ j < 4, s7.mem (sp1 + BitVec.ofNat 64 (8 + j)) = m (addr (a.epoch + 4 + j)) := fun j hj => by
    have hsp8_nat : (sp1 + 8#64).toNat = sp0.toNat - 112 + 8 := stack_add_toNat hstkBounds 8 (by omega)
    have hsp8_fit : Fits (sp1 + 8#64).toNat 4 := by unfold Fits; rw [hsp8_nat]; unfold stackBoundVal at hstkBounds; omega
    have hsp8_eq : addr (sp1 + 8#64).toNat = sp1 + 8#64 := by
      apply BitVec.eq_of_toNat_eq; unfold addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (sp1 + 8#64).isLt]
    have hsp8_j : sp1 + BitVec.ofNat 64 (8 + j) = addr ((sp1 + 8#64).toNat + j) := by
      rw [← bv_ofNat_add 8 j, ← BitVec.add_assoc, show BitVec.ofNat 64 8 = 8#64 from rfl]
      nth_rw 1 [← hsp8_eq]
      rw [addr_add_nat _ j (by unfold Fits at hsp8_fit; omega)]
    rw [hs7_mem, hsp8_j]; nth_rw 1 [← hsp8_eq]
    rw [store32Mem_byte _ _ _ hsp8_fit j hj, extractLsb_ofNat64_hi_byte m a.epoch hEFits j hj]
  have hs7_slotDom : ∀ j < 4, s7.mem (sp1 + BitVec.ofNat 64 j) = m (addr (a.domain_type + j)) := fun j hj => by
    rw [hs7_mem, store32Mem_outside_stack_off _ _ 8 j (by omega) (by omega) (Or.inl (by omega)) hle112 hstkBounds.2,
      hs5_mem, store32Mem_outside_stack_off _ _ 4 j (by omega) (by omega) (Or.inl (by omega)) hle112 hstkBounds.2]
    exact hs4_slotDom j hj
  have hs7_slotEpLo : ∀ j < 4, s7.mem (sp1 + BitVec.ofNat 64 (4 + j)) = m (addr (a.epoch + j)) := fun j hj => by
    rw [hs7_mem, store32Mem_outside_stack_off _ _ 8 (4 + j) (by omega) (by omega) (Or.inl (by omega)) hle112 hstkBounds.2]
    exact hs5_slotEpLo j hj
  have hs7_slotOut : read64Mem s7.mem (sp1 + 56#64) = addr a.out := by
    rw [hs7_mem, read64Mem_store32Mem_disjoint _ _ 8 56 (by omega) (by omega) (Or.inl (by omega)) hle112 hstkBounds.2,
      hs5_mem, read64Mem_store32Mem_disjoint _ _ 4 56 (by omega) (by omega) (Or.inl (by omega)) hle112 hstkBounds.2,
      hs4_mem]
    nth_rw 1 [← BitVec.add_zero sp1]
    rw [read64Mem_store32Mem_disjoint _ _ 0 56 (by omega) (by omega) (Or.inl (by omega)) hle112 hstkBounds.2]
    exact hs2_slotOut
  have hs7_slotRa : read64Mem s7.mem (sp1 + 96#64) = e.cpu.reg 1#5 := by
    rw [hs7_mem, read64Mem_store32Mem_disjoint _ _ 8 96 (by omega) (by omega) (Or.inl (by omega)) hle112 hstkBounds.2,
      hs5_mem, read64Mem_store32Mem_disjoint _ _ 4 96 (by omega) (by omega) (Or.inl (by omega)) hle112 hstkBounds.2,
      hs4_mem]
    nth_rw 1 [← BitVec.add_zero sp1]
    rw [read64Mem_store32Mem_disjoint _ _ 0 96 (by omega) (by omega) (Or.inl (by omega)) hle112 hstkBounds.2]
    exact hs2_slotRa
  have hs7_slot48 : u64At s7.mem (sp1 + 48#64).toNat = (u64At m a.epoch + seedLookaheadOffset a.preset) % 2 ^ 64 := by
    have h48 : read64Mem s7.mem (sp1 + 48#64) = read64Mem s2.mem (sp1 + 48#64) := by
      rw [hs7_mem, read64Mem_store32Mem_disjoint _ _ 8 48 (by omega) (by omega) (Or.inl (by omega)) hle112 hstkBounds.2,
        hs5_mem, read64Mem_store32Mem_disjoint _ _ 4 48 (by omega) (by omega) (Or.inl (by omega)) hle112 hstkBounds.2,
        hs4_mem]
      nth_rw 1 [← BitVec.add_zero sp1]
      rw [read64Mem_store32Mem_disjoint _ _ 0 48 (by omega) (by omega) (Or.inl (by omega)) hle112 hstkBounds.2]
    have hfit48 : Fits (sp1 + 48#64).toNat 8 := by
      unfold Fits; rw [stack_add_toNat hstkBounds 48 (by omega)]; unfold stackBoundVal at hstkBounds; omega
    have had48 : addr (sp1 + 48#64).toNat = sp1 + 48#64 := by
      apply BitVec.eq_of_toNat_eq; unfold addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (sp1 + 48#64).isLt]
    have hc := congrArg BitVec.toNat h48
    rw [← had48, read64Mem_eq_ofNat_u64At s7.mem _ hfit48, read64Mem_eq_ofNat_u64At s2.mem _ hfit48,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u64At_lt s7.mem _),
      Nat.mod_eq_of_lt (u64At_lt s2.mem _)] at hc
    rw [hc, hs2_slot48]
  have hs7_out : ∀ q, ¬stack e q → s7.mem q = m q := fun q hnq => by
    rw [hs7_mem]; exact (store32Mem_outside_stack hbound hstkBounds 8 (by omega) _ q hnq).trans (hs5_out q hnq)
  have hev7 : mkEvent s6 i_22 = { pc := e.layout.caller + 0x24#64, sp := sp1, accesses := [⟨true, sp1 + 8#64, 4⟩], target := none } := by
    simp [mkEvent, instrAccesses, hs6_pc, hs6_reg (r := 2#5) (by decide), hs5_reg, hs4_reg, hs3_reg (r := 2#5) (by decide), hs2_reg, hs1_reg, hpfx.sp, sp1, sp0]

  -- 0x26: i_24 (c.addi4spn a1, sp, 48)
  have hhw24 : expectedHalfAt e.layout a.preset 0x26 = 0x180c#16 := by
    rw [staticHalf e.layout a.preset 0x26 (by decide) (by decide) (by decide)]
    cases a.preset <;> decide
  have hsp : sp = .Regidx 2#5 := congrArg regidx.Regidx (by decide)
  have hexp24 : (executeSupported i_24).run (setNextPC m7 (cpuAdvance s7 2).pc) =
      .ok (.ExecuteAs (.Make_instruction_I (.ITYPE (0#2 +++ (12#8 +++ 0#2), .Regidx 2#5, .Regidx 11#5, .ADDI))))
        (setNextPC m7 (cpuAdvance s7 2).pc) := by
    have hcr3 : creg2reg_idx (.Cregidx 3#3) = .Regidx 11#5 := congrArg regidx.Regidx (by decide)
    simp only [executeSupported, executeScalar, hsp, hcr3]; rfl
  have hexec24 : (executeSupported (.Make_instruction_I (.ITYPE (0#2 +++ (12#8 +++ 0#2), .Regidx 2#5, .Regidx 11#5, .ADDI)))).run
        (setNextPC m7 (cpuAdvance s7 2).pc) =
      .ok (.Retire_Success ())
        (writeGpr (setNextPC m7 (cpuAdvance s7 2).pc) 11#5 (s7.reg 2#5 + (0#2 +++ (12#8 +++ 0#2)).zeroExtend 64)) := by
    have he := exec_ITYPE (setNextPC m7 (cpuAdvance s7 2).pc) s7 (hag7.regs.next _) (0#2 +++ (12#8 +++ 0#2)) 2#5 11#5 .ADDI
    simpa only [show ((0#2 +++ (12#8 +++ 0#2) : BitVec 12).signExtend 64) = (0#2 +++ (12#8 +++ 0#2)).zeroExtend 64 from by decide] using he
  obtain ⟨m8, hs8, hb8, hag8⟩ := step_rvc_gpr hb7 hag7 hcaller hbase8 hs7_load 0x26 hs7_pc (by decide) (by decide)
    0x180c#16 hhw24 (by decide) i_24 (dec16_part1 m7 hb7.misa).2.2.2.2.2.2.2.2.2.2.1 _ 11#5 _ hexp24 hexec24 rfl
  obtain ⟨s8, hs8_eq⟩ : ∃ s8, s8 = cpuStep s7 i_24 := ⟨_, rfl⟩
  rw [← hs8_eq] at hag8
  have hs8_pc : s8.pc = e.layout.caller + 0x28#64 := by rw [hs8_eq, cpuStep, cpuPut_pc]; simp [cpuAdvance, hs7_pc, BitVec.add_assoc]
  have hs8_mem : s8.mem = s7.mem := by rw [hs8_eq, cpuStep, cpuPut_mem, cpuAdvance_mem]
  have hs8_load : CodeLoaded a.preset e.layout s8.mem := by rw [hs8_mem]; exact hs7_load
  have hs8_a1 : s8.reg 11#5 = sp1 + 48#64 := by
    rw [hs8_eq, cpuStep, show BitVec.ofNat 5 (8 + (3#3 : BitVec 3).toNat) = 11#5 from by decide,
      cpuPut_reg_eq _ (by decide), hs7_reg, hs6_reg (r := 2#5) (by decide), hs5_reg, hs4_reg,
      hs3_reg (r := 2#5) (by decide), hs2_reg, hs1_reg, hpfx.sp,
      show (0#2 +++ (12#8 +++ 0#2) : BitVec 12).zeroExtend 64 = 48#64 from by decide]
  have hs8_reg {r : Reg} (hr11 : r ≠ 11#5) : s8.reg r = s7.reg r := by
    rw [hs8_eq, cpuStep, show BitVec.ofNat 5 (8 + (3#3 : BitVec 3).toNat) = 11#5 from by decide,
      cpuPut_reg_ne _ 11#5 r hr11]; rfl
  have hev8 : mkEvent s7 i_24 = { pc := e.layout.caller + 0x26#64, sp := sp1, accesses := [], target := none } := by
    simp [mkEvent, instrAccesses, hs7_pc, hs7_reg (r := 2#5), hs6_reg (r := 2#5) (by decide),
      hs5_reg, hs4_reg, hs3_reg (r := 2#5) (by decide), hs2_reg, hs1_reg, hpfx.sp, sp1, sp0]

  -- 0x28: i_26 (c.addi4spn a2, sp, 64)
  have hhw26 : expectedHalfAt e.layout a.preset 0x28 = 0x0090#16 := by
    rw [staticHalf e.layout a.preset 0x28 (by decide) (by decide) (by decide)]
    cases a.preset <;> decide
  have hexp26 : (executeSupported i_26).run (setNextPC m8 (cpuAdvance s8 2).pc) =
      .ok (.ExecuteAs (.Make_instruction_I (.ITYPE (0#2 +++ (16#8 +++ 0#2), .Regidx 2#5, .Regidx 12#5, .ADDI))))
        (setNextPC m8 (cpuAdvance s8 2).pc) := by
    have hcr4 : creg2reg_idx (.Cregidx 4#3) = .Regidx 12#5 := congrArg regidx.Regidx (by decide)
    simp only [executeSupported, executeScalar, hsp, hcr4]; rfl
  have hexec26 : (executeSupported (.Make_instruction_I (.ITYPE (0#2 +++ (16#8 +++ 0#2), .Regidx 2#5, .Regidx 12#5, .ADDI)))).run
        (setNextPC m8 (cpuAdvance s8 2).pc) =
      .ok (.Retire_Success ())
        (writeGpr (setNextPC m8 (cpuAdvance s8 2).pc) 12#5 (s8.reg 2#5 + (0#2 +++ (16#8 +++ 0#2)).zeroExtend 64)) := by
    have he := exec_ITYPE (setNextPC m8 (cpuAdvance s8 2).pc) s8 (hag8.regs.next _) (0#2 +++ (16#8 +++ 0#2)) 2#5 12#5 .ADDI
    simpa only [show ((0#2 +++ (16#8 +++ 0#2) : BitVec 12).signExtend 64) = (0#2 +++ (16#8 +++ 0#2)).zeroExtend 64 from by decide] using he
  obtain ⟨m9, hs9, hb9, hag9⟩ := step_rvc_gpr hb8 hag8 hcaller hbase8 hs8_load 0x28 hs8_pc (by decide) (by decide)
    0x0090#16 hhw26 (by decide) i_26 (dec16_part1 m8 hb8.misa).2.2.2.2.2.2.2.2.2.2.2 _ 12#5 _ hexp26 hexec26 rfl
  obtain ⟨s9, hs9_eq⟩ : ∃ s9, s9 = cpuStep s8 i_26 := ⟨_, rfl⟩
  rw [← hs9_eq] at hag9
  have hs9_pc : s9.pc = e.layout.caller + 0x2a#64 := by rw [hs9_eq, cpuStep, cpuPut_pc]; simp [cpuAdvance, hs8_pc, BitVec.add_assoc]
  have hs9_mem : s9.mem = s7.mem := by rw [hs9_eq, cpuStep, cpuPut_mem, cpuAdvance_mem, hs8_mem]
  have hs9_load : CodeLoaded a.preset e.layout s9.mem := by rw [hs9_mem]; exact hs7_load
  have hs9_a2 : s9.reg 12#5 = sp1 + 64#64 := by
    rw [hs9_eq, cpuStep, show BitVec.ofNat 5 (8 + (4#3 : BitVec 3).toNat) = 12#5 from by decide,
      cpuPut_reg_eq _ (by decide), hs8_reg (r := 2#5) (by decide), hs7_reg, hs6_reg (r := 2#5) (by decide),
      hs5_reg, hs4_reg, hs3_reg (r := 2#5) (by decide), hs2_reg, hs1_reg, hpfx.sp,
      show (0#2 +++ (16#8 +++ 0#2) : BitVec 12).zeroExtend 64 = 64#64 from by decide]
  have hs9_reg {r : Reg} (hr12 : r ≠ 12#5) : s9.reg r = s8.reg r := by
    rw [hs9_eq, cpuStep, show BitVec.ofNat 5 (8 + (4#3 : BitVec 3).toNat) = 12#5 from by decide,
      cpuPut_reg_ne _ 12#5 r hr12]; rfl
  have hev9 : mkEvent s8 i_26 = { pc := e.layout.caller + 0x28#64, sp := sp1, accesses := [], target := none } := by
    simp [mkEvent, instrAccesses, hs8_pc, hs8_reg (r := 2#5) (by decide), hs7_reg (r := 2#5),
      hs6_reg (r := 2#5) (by decide), hs5_reg, hs4_reg, hs3_reg (r := 2#5) (by decide),
      hs2_reg, hs1_reg, hpfx.sp, sp1, sp0]

  -- The linked AUIPC starts the signed RANDAO call.
  let disp := e.layout.mixDisp
  let upperInst := seedAuipc disp
  let lowerInst := seedJalr disp
  have hw28 : expectedWordAt e.layout a.preset 0x2a = callUpper disp :=
    (linkedCallWords e.layout a.preset).1
  have hnr28 := fullWidth hw28 (callUpper_tag disp)
  have hexec28 := run_UTYPE_AUIPC (setNextPC m9 (cpuAdvance s9 4).pc) s9
    (hag9.regs.next _) 1#5 (relocationHigh disp)
  obtain ⟨m10, hs10, hb10, hag10⟩ := step_base_gpr hb9 hag9 hcaller hbase8 hs9_load
    0x2a hs9_pc (by decide) (by decide) (callUpper disp) hw28 hnr28 upperInst
    (callWordsDecode disp m9 hb9).1 1#5 _ hexec28 rfl
  obtain ⟨s10, hs10_eq⟩ : ∃ s10, s10 = cpuStep s9 upperInst := ⟨_, rfl⟩
  rw [← hs10_eq] at hag10
  have hs10_pc : s10.pc = e.layout.caller + 0x2e#64 := by
    rw [hs10_eq]; dsimp only [upperInst, seedAuipc, cpuStep]; rw [cpuPut_pc]
    simp [cpuAdvance, hs9_pc, BitVec.add_assoc]
  have hs10_mem : s10.mem = s7.mem := by
    rw [hs10_eq]; dsimp only [upperInst, seedAuipc, cpuStep]; rw [cpuPut_mem, cpuAdvance_mem, hs9_mem]
  have hs10_load : CodeLoaded a.preset e.layout s10.mem := by rw [hs10_mem]; exact hs7_load
  have hs10_ra : s10.reg 1#5 =
      e.layout.caller + 0x2a#64 + (relocationHigh disp ++ 0#12).signExtend 64 := by
    rw [hs10_eq]; dsimp only [upperInst, seedAuipc, cpuStep]; rw [cpuPut_reg_eq _ (by decide), hs9_pc]
  have hs10_reg {r : Reg} (hr1 : r ≠ 1#5) : s10.reg r = s9.reg r := by
    rw [hs10_eq]; dsimp only [upperInst, seedAuipc, cpuStep]; rw [cpuPut_reg_ne _ 1#5 r hr1]; rfl
  have hev10 : mkEvent s9 upperInst = { pc := e.layout.caller + 0x2a#64, sp := sp1, accesses := [], target := none } := by
    simp [mkEvent, upperInst, instrAccesses, hs9_pc, hs9_reg (r := 2#5) (by decide), hs8_reg (r := 2#5) (by decide),
      hs7_reg, hs6_reg (r := 2#5) (by decide), hs5_reg, hs4_reg, hs3_reg (r := 2#5) (by decide),
      hs2_reg, hs1_reg, hpfx.sp, sp1, sp0]

  -- The unrelaxed JALR uses the signed low 12 bits and returns to caller + 0x32.
  have hw2c : expectedWordAt e.layout a.preset 0x2e = callLower disp :=
    (linkedCallWords e.layout a.preset).2.1
  have hnr2c := fullWidth hw2c (callLower_tag disp)
  have hSumMix : s10.reg 1#5 + (relocationLow disp).signExtend 64 = e.layout.mix := by
    rw [hs10_ra, BitVec.add_assoc]
    change e.layout.caller + 0x2a#64 + signedDisplacement e.layout.mixDisp = e.layout.mix
    rw [hLayout.mixSigned]
    unfold Layout.mixDisp
    bv_omega
  have ht2_mix : (s10.reg 1#5 + (relocationLow disp).signExtend 64).toNat % 2 = 0 := by
    rw [hSumMix]
    have h := hLayout.mixAligned
    change e.layout.mix.toNat.testBit 0 = false at h
    rw [Nat.testBit_zero] at h
    have hn := of_decide_eq_false h
    omega
  obtain ⟨m11, hs11, hb11, hag11⟩ := step_jalr_at hb10 hag10 hcaller hbase8 hs10_load
    0x2e hs10_pc (by decide) (by decide) (callLower disp) hw2c hnr2c
    (relocationLow disp) 1#5 1#5 (callWordsDecode disp m10 hb10).2 ht2_mix
  obtain ⟨s11, hs11_eq⟩ : ∃ s11, s11 = cpuStep s10 lowerInst := ⟨_, rfl⟩
  rw [← hs11_eq] at hag11
  have hs11_pc : s11.pc = e.layout.mix := by
    rw [hs11_eq]; dsimp only [lowerInst, seedJalr, cpuStep]; rw [and_not_one_eq_self _ ht2_mix, hSumMix, cpuPut_pc]
  have hs11_mem : s11.mem = s7.mem := by rw [hs11_eq]; dsimp only [lowerInst, seedJalr, cpuStep]; rw [cpuPut_mem, hs10_mem]
  have hs11_ra : s11.reg 1#5 = e.layout.caller + 0x32#64 := by
    rw [hs11_eq]; dsimp only [lowerInst, seedJalr, cpuStep]; rw [cpuPut_reg_eq _ (by decide), cpuAdvance, hs10_pc, BitVec.add_assoc]; rfl
  have hs11_reg {r : Reg} (hr1 : r ≠ 1#5) : s11.reg r = s10.reg r := by
    rw [hs11_eq]; dsimp only [lowerInst, seedJalr, cpuStep]; rw [cpuPut_reg_ne _ 1#5 r hr1]; rfl
  have hev11 : mkEvent s10 lowerInst = { pc := e.layout.caller + 0x2e#64, sp := sp1, accesses := [], target := some (e.layout.mix) } := by
    have hsp10 : s10.reg 2#5 = sp1 := by
      rw [hs10_reg (by decide), hs9_reg (by decide), hs8_reg (by decide), hs7_reg,
        hs6_reg (by decide), hs5_reg, hs4_reg, hs3_reg (by decide), hs2_reg, hs1_reg, hpfx.sp]
    have htarg : (s10.reg 1#5 + (relocationLow disp).signExtend 64) &&& (~~~1#64) = e.layout.mix := by
      rw [and_not_one_eq_self _ ht2_mix, hSumMix]
    have h := htarg
    simp only [mkEvent, lowerInst, instrAccesses, hs10_pc, hsp10, h]

  have hPreMix : PreMixState e m a s11 :=
    { pc := hs11_pc
      ra := hs11_ra
      sp := by
        rw [hs11_reg (by decide), hs10_reg (by decide), hs9_reg (by decide), hs8_reg (by decide),
          hs7_reg, hs6_reg (by decide), hs5_reg, hs4_reg, hs3_reg (by decide), hs2_reg, hs1_reg, hpfx.sp]
      a0 := by
        rw [hs11_reg (by decide), hs10_reg (by decide), hs9_reg (by decide), hs8_reg (by decide),
          hs7_reg, hs6_reg (by decide), hs5_reg, hs4_reg, hs3_reg (by decide), hs2_reg, hs1_reg, hpfx.a0]
      a1 := by rw [hs11_reg (by decide), hs10_reg (by decide), hs9_reg (by decide), hs8_a1]
      a2 := by rw [hs11_reg (by decide), hs10_reg (by decide), hs9_a2]
      args13_17 := fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl
        · simp only [↓reduceIte]
          rw [hs11_reg (by decide), hs10_reg (by decide), hs9_reg (by decide), hs8_reg (by decide),
            hs7_reg, hs6_reg (by decide), hs5_reg, hs4_reg, hs3_reg (by decide), hs2_reg, hs1_reg, hpfx.a3]
        all_goals
          (simp only [show (14 : Nat) ≠ 13 by decide, show (15 : Nat) ≠ 13 by decide,
             show (16 : Nat) ≠ 13 by decide, show (17 : Nat) ≠ 13 by decide, ↓reduceIte]
           rw [hs11_reg (by decide), hs10_reg (by decide), hs9_reg (by decide), hs8_reg (by decide),
             hs7_reg, hs6_reg (by decide), hs5_reg, hs4_reg, hs3_reg (by decide), hs2_reg, hs1_reg]
           exact hpfx.rest14_17 _ (by decide))
      pres := fun r hr => by
        by_cases hr2 : r = 2
        · subst hr2; simp only [↓reduceIte]
          rw [hs11_reg (r := 2#5) (by decide), hs10_reg (r := 2#5) (by decide),
            hs9_reg (r := 2#5) (by decide), hs8_reg (r := 2#5) (by decide), hs7_reg,
            hs6_reg (r := 2#5) (by decide), hs5_reg, hs4_reg, hs3_reg (r := 2#5) (by decide),
            hs2_reg, hs1_reg, hpfx.sp]
        · simp only [hr2, ↓reduceIte]
          have hne_r := lp64d_preserved_ne hr hr2
          rw [hs11_reg hne_r.2.1, hs10_reg hne_r.2.1, hs9_reg hne_r.2.2.2.2.2.2.2.1,
            hs8_reg hne_r.2.2.2.2.2.2.1, hs7_reg, hs6_reg hne_r.2.2.2.1, hs5_reg, hs4_reg,
            hs3_reg hne_r.2.2.2.2.1, hs2_reg, hs1_reg]
          simpa [hr2] using hpfx.pres r hr
      loaded := by rw [hs11_mem]; exact hs7_load
      slotRa := by rw [hs11_mem]; exact hs7_slotRa
      slotOut := by rw [hs11_mem]; exact hs7_slotOut
      slotEpoch := by rw [hs11_mem]; exact hs7_slot48
      slotDom := fun j hj => by rw [hs11_mem]; exact hs7_slotDom j hj
      slotEpLo := fun j hj => by rw [hs11_mem]; exact hs7_slotEpLo j hj
      slotEpHi := fun j hj => by rw [hs11_mem]; exact hs7_slotEpHi j hj
      outside := fun q hnq => by rw [hs11_mem]; exact hs7_out q hnq }

  refine ⟨m11, s11, hb11, hag11, hPreMix, fun mf f tailEvs htail => ?_⟩
  have w11 := SailWalk.step' (by rw [hs10_pc]; exact (hne 0x2e (by decide)).1) (by rw [hs10_pc]; exact (hne 0x2e (by decide)).2)
    hs11 rfl hs11_eq hag11 htail
  have w10 := SailWalk.step' (by rw [hs9_pc]; exact (hne 0x2a (by decide)).1) (by rw [hs9_pc]; exact (hne 0x2a (by decide)).2)
    hs10 rfl hs10_eq hag10 w11
  have w9 := SailWalk.step' (by rw [hs8_pc]; exact (hne 0x28 (by decide)).1) (by rw [hs8_pc]; exact (hne 0x28 (by decide)).2)
    hs9 rfl hs9_eq hag9 w10
  have w8 := SailWalk.step' (by rw [hs7_pc]; exact (hne 0x26 (by decide)).1) (by rw [hs7_pc]; exact (hne 0x26 (by decide)).2)
    hs8 rfl hs8_eq hag8 w9
  have w7 := SailWalk.step' (by rw [hs6_pc]; exact (hne 0x24 (by decide)).1) (by rw [hs6_pc]; exact (hne 0x24 (by decide)).2)
    hs7 rfl hs7_eq hag7 w8
  have w6 := SailWalk.step' (by rw [hs5_pc]; exact (hne 0x20 (by decide)).1) (by rw [hs5_pc]; exact (hne 0x20 (by decide)).2)
    hs6 rfl hs6_eq hag6 w7
  have w5 := SailWalk.step' (by rw [hs4_pc]; exact (hne 0x1e (by decide)).1) (by rw [hs4_pc]; exact (hne 0x1e (by decide)).2)
    hs5 rfl hs5_eq hag5 w6
  have w4 := SailWalk.step' (by rw [hs3_pc]; exact (hne 0x1c (by decide)).1) (by rw [hs3_pc]; exact (hne 0x1c (by decide)).2)
    hs4 rfl hs4_eq hag4 w5
  have w3 := SailWalk.step' (by rw [hs2_pc]; exact (hne 0x18 (by decide)).1) (by rw [hs2_pc]; exact (hne 0x18 (by decide)).2)
    hs3 rfl hs3_eq hag3 w4
  have w2 := SailWalk.step' (by rw [hs1_pc]; exact (hne 0x16 (by decide)).1) (by rw [hs1_pc]; exact (hne 0x16 (by decide)).2)
    hs2 rfl hs2_eq hag2 w3
  have w1 := SailWalk.step' (by rw [hpc12]; exact (hne 0x14 (by decide)).1) (by rw [hpc12]; exact (hne 0x14 (by decide)).2)
    hs1 rfl hs1_eq hag1 w2
  have w0 := SailWalk.step'
    (by rw [hCheckPC]; exact (hne 0x12 (by decide)).1)
    (by rw [hCheckPC]; exact (hne 0x12 (by decide)).2) hSubStep rfl rfl hag w1
  rw [hSubEvent, hev1, hev2, hev3, hev4, hev5, hev6, hev7, hev8, hev9, hev10, hev11] at w0
  exact w0

/-! ### Mix Callee Composition (`0x70..`) -/

private theorem within_apart_of_disjoint {a1 n1 a2 n2 : Nat}
    (_hn1 : 0 < n1) (_hn2 : 0 < n2) (hf1 : Fits a1 n1) (_hf2 : Fits a2 n2)
    (hdisj : ∀ p : Address, Within a1 n1 p → ¬Within a2 n2 p) :
    Apart a1 n1 a2 n2 := by
  by_contra hna
  unfold Apart at hna
  have h1 : a2 < a1 + n1 := by omega
  have h2 : a1 < a2 + n2 := by omega
  let m0 := max a1 a2
  have hm0_lt : m0 < 2 ^ 64 := by
    unfold Fits at hf1; dsimp only [m0]; omega
  let q : Address := addr m0
  have hq_nat : q.toNat = m0 := by
    simp only [q, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm0_lt]
  have hw1 : Within a1 n1 q := by unfold Within; rw [hq_nat]; dsimp only [m0]; omega
  have hw2 : Within a2 n2 q := by unfold Within; rw [hq_nat]; dsimp only [m0]; omega
  exact hdisj q hw1 hw2

private theorem le_foldl_max (l : List Nat) (init : Nat) : init ≤ l.foldl max init := by
  induction l generalizing init with
  | nil => exact le_refl _
  | cons _ tl ih => exact Nat.le_trans (Nat.le_max_left _ _) (ih _)

private theorem foldl_max_le (l : List Nat) (init bound : Nat)
    (hinit : init ≤ bound) (hl : ∀ x ∈ l, x ≤ bound) :
    l.foldl max init ≤ bound := by
  induction l generalizing init with
  | nil => exact hinit
  | cons hd tl ih =>
    exact ih (max init hd) (Nat.max_le.mpr ⟨hinit, hl hd List.mem_cons_self⟩)
      (fun x hx => hl x (List.mem_cons_of_mem _ hx))

private theorem stackUse_append (e : SeedEnv) (evs1 evs2 : List Event) :
    stackUse e (evs1 ++ evs2) = max (stackUse e evs1) (stackUse e evs2) := by
  unfold stackUse
  have hgen : ∀ (l1 l2 : List Nat) (a : Nat), (l1 ++ l2).foldl max a = max (l1.foldl max a) (l2.foldl max 0) := by
    intro l1; induction l1 with
    | nil =>
      intro l2 a; simp only [List.nil_append, List.foldl_nil]
      induction l2 generalizing a with
      | nil => simp
      | cons x tl ih =>
        simp only [List.foldl_cons, Nat.zero_max]
        rw [ih (max a x), ih x]
        omega
    | cons x l1 ih =>
      intro l2 a; simp only [List.cons_append, List.foldl_cons]
      exact ih l2 (max a x)
  rw [List.map_append, hgen]

private theorem stackUse_le_of_all (e : SeedEnv)
    (evs : List Event) (bound : Nat)
    (h : ∀ ev ∈ evs, (e.cpu.reg 2 - ev.sp).toNat ≤ bound) :
    stackUse e evs ≤ bound := by
  unfold stackUse
  apply foldl_max_le _ 0 bound (Nat.zero_le _)
  intro x hx
  simp only [List.mem_map] at hx
  rcases hx with ⟨ev, hev, rfl⟩
  exact h ev hev

private def mixArgs (a : Args) (sp1 : Addr) : Lantern.Reference.GetRandaoMix.Args :=
  { preset := a.preset
    state := a.state
    epoch := (sp1 + 48#64).toNat
    out := (sp1 + 64#64).toNat }

def mkMixEnv (e : SeedEnv) (p : Preset) (m11 : SailMachine) (s11 : CPU) :
    Env :=
  { sail := m11
    cpu := s11
    base := e.layout.mix
    textBytes := Lantern.RISCV64.lantern_get_randao_mix.presetTextBytes p
    entryOffset := 0
    bound := 0
    calleeName := fun _ => ""
    view := StateAgrees ramWindowPred m11 s11
    board := ScalarBoard m11 ∧ ∀ q, ramWindowPred q 1 = true → RAMWindow q 1
    placed := Lantern.RISCV64.lantern_get_randao_mix.CodePlaced p (e.layout.mix) s11.mem
    imageRead := ∀ q, Within (e.layout.mix).toNat
      (Lantern.RISCV64.lantern_get_randao_mix.fetchTextBytes p) q → ramWindowPred q 1 = true
    canRead := ramWindowPred
    canWrite := ramWindowPred
    execRun := Lantern.RISCV64.lantern_get_randao_mix.SailWalk ramWindowPred }

private structure MixExitState (e : SeedEnv)
    (m : Lantern.Reference.Memory) (a : Args) (s : CPU) : Prop where
  pc : s.pc = e.layout.caller + 0x32#64
  sp : s.reg 2#5 = e.cpu.reg 2#5 - 112#64
  a3 : s.reg 13#5 = BitVec.ofNat 64 (32 * (shiftedEpoch a.preset (u64At m a.epoch) % Lantern.Reference.GetRandaoMix.epochsPerHistoricalVector a.preset))
  a4 : s.reg 14#5 = addr (a.state + Lantern.Reference.GetRandaoMix.randaoMixesOffset a.preset +
    32 * (shiftedEpoch a.preset (u64At m a.epoch) % Lantern.Reference.GetRandaoMix.epochsPerHistoricalVector a.preset))
  a5 : s.reg 15#5 = e.cpu.reg 15#5
  a6 : s.reg 16#5 = read64Mem m (addr (a.state + Lantern.Reference.GetRandaoMix.randaoMixesOffset a.preset +
    32 * (shiftedEpoch a.preset (u64At m a.epoch) % Lantern.Reference.GetRandaoMix.epochsPerHistoricalVector a.preset) + 16))
  a7 : s.reg 17#5 = read64Mem m (addr (a.state + Lantern.Reference.GetRandaoMix.randaoMixesOffset a.preset +
    32 * (shiftedEpoch a.preset (u64At m a.epoch) % Lantern.Reference.GetRandaoMix.epochsPerHistoricalVector a.preset) + 24))
  pres : ∀ r ∈ lp64dPreservedRegs, s.reg (BitVec.ofNat 5 r) =
    if r = 2 then e.cpu.reg 2#5 - 112#64 else e.cpu.reg (BitVec.ofNat 5 r)
  loaded : CodeLoaded a.preset e.layout s.mem
  slotRa : read64Mem s.mem (e.cpu.reg 2#5 - 112#64 + 96#64) = e.cpu.reg 1#5
  slotOut : read64Mem s.mem (e.cpu.reg 2#5 - 112#64 + 56#64) = addr a.out
  slotDom : ∀ j < 4, s.mem (e.cpu.reg 2#5 - 112#64 + BitVec.ofNat 64 j) = m (addr (a.domain_type + j))
  slotEpLo : ∀ j < 4, s.mem (e.cpu.reg 2#5 - 112#64 + BitVec.ofNat 64 (4 + j)) = m (addr (a.epoch + j))
  slotEpHi : ∀ j < 4, s.mem (e.cpu.reg 2#5 - 112#64 + BitVec.ofNat 64 (8 + j)) = m (addr (a.epoch + 4 + j))
  slotMix : ∀ j < 32, s.mem (e.cpu.reg 2#5 - 112#64 + BitVec.ofNat 64 (64 + j)) =
    m (addr (a.state + Lantern.Reference.GetRandaoMix.randaoMixesOffset a.preset +
      32 * (shiftedEpoch a.preset (u64At m a.epoch) % Lantern.Reference.GetRandaoMix.epochsPerHistoricalVector a.preset) + j))
  outside : ∀ q, ¬stack e q → s.mem q = m q

private theorem mixEnv_ready {e : SeedEnv}
    {m : Lantern.Reference.Memory} {a : Args} (hr : RunEnv e m a)
    {m11 : SailMachine} {s11 : CPU}
    (hb11 : ScalarBoard m11) (hag11 : StateAgrees ramWindowPred m11 s11)
    (hpm : PreMixState e m a s11) :
    let sp1 := e.cpu.reg 2#5 - 112#64
    let ma := mixArgs a sp1
    let eMix := mkMixEnv e a.preset m11 s11
    Lantern.Reference.GetRandaoMix.spec.entry s11.mem ma ∧
    Lantern.RISCV64.lantern_get_randao_mix.HasImage eMix a.preset ∧
    Admissible (Lantern.Reference.GetRandaoMix.argsList ma)
      (Lantern.Reference.GetRandaoMix.spec.stackBound .riscv64 s11.mem ma)
      (Lantern.Reference.GetRandaoMix.spec.readable s11.mem ma)
      (Lantern.Reference.GetRandaoMix.spec.writable s11.mem ma) eMix s11.mem := by
  have ⟨hfix, hadm, hent⟩ := hr
  rcases hfix with ⟨hLayout, _, _, _, hPlacedEq, _, hcrEq, hcwEq, _⟩
  have hbase8 := hLayout.callerAligned
  have hcaller := hLayout.callerRAM
  have hplaced0 : RAMWindow e.base e.textBytes := hPlacedEq ▸ hadm.placed
  have hbound : e.bound = stackBoundVal := hadm.stackBound
  have hstkBounds : 0x80000000 + stackBoundVal ≤ (e.cpu.reg 2#5).toNat ∧ (e.cpu.reg 2#5).toNat ≤ 0x100000000 := by
    have h := hadm.stackRAM
    change 0x80000000 + stackBoundVal ≤ (e.cpu.reg 2).toNat ∧ (e.cpu.reg 2).toNat ≤ 0x100000000 at h
    simpa [show (2 : Reg) = 2#5 from rfl] using h
  have hspAl : (e.cpu.reg 2#5).toNat % 16 = 0 := hadm.spAligned
  let sp0 := e.cpu.reg 2#5
  let sp1 := sp0 - 112#64
  have ⟨_, hsp1_nat⟩ := stack_ge_bound hstkBounds
  have h48_nat : (sp1 + 48#64).toNat = sp0.toNat - 112 + 48 := stack_add_toNat hstkBounds 48 (by omega)
  have h64_nat : (sp1 + 64#64).toNat = sp0.toNat - 112 + 64 := stack_add_toNat hstkBounds 64 (by omega)
  have hstk64_sub : ∀ p, Within (sp1 + 64#64).toNat 32 p → stack e p := fun p hp => by
    unfold Within at hp; rw [h64_nat] at hp
    unfold stack; rw [hbound, show (2 : Reg) = 2#5 from rfl]
    dsimp only [sp0] at *; unfold stackBoundVal at *; omega
  have hstk48_sub : ∀ p, Within (sp1 + 48#64).toNat 8 p → stack e p := fun p hp => by
    unfold Within at hp; rw [h48_nat] at hp
    unfold stack; rw [hbound, show (2 : Reg) = 2#5 from rfl]
    dsimp only [sp0] at *; unfold stackBoundVal at *; omega
  have hMixEnt : Lantern.Reference.GetRandaoMix.spec.entry s11.mem (mixArgs a sp1) := by
    dsimp only [mixArgs]
    refine ⟨hent.1, statePrefixFits (m := m) hent, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact stack_align8_of_sub hstkBounds hspAl 48 (by omega) (by decide)
    · unfold Fits; rw [h48_nat]; dsimp only [sp0] at *; unfold stackBoundVal at hstkBounds; omega
    · exact stack_align8_of_sub hstkBounds hspAl 64 (by omega) (by decide)
    · unfold Fits; rw [h64_nat]; dsimp only [sp0] at *; unfold stackBoundVal at hstkBounds; omega
    · have hstPos : 0 < Lantern.Reference.GetRandaoMix.beaconStateMinBytes a.preset := by
        cases a.preset <;> decide
      have hfit64 : Fits (sp1 + 64#64).toNat 32 := by
        unfold Fits; dsimp only [sp1, sp0] at *; rw [h64_nat]; unfold stackBoundVal at hstkBounds; omega
      exact within_apart_of_disjoint (by omega) hstPos hfit64 (statePrefixFits (m := m) hent)
        (fun q hq hst_q => (hadm.stackApart q (hstk64_sub q hq)).2.1 (statePrefixReadable (m := m) hent hst_q))
    · unfold Apart; rw [h48_nat, h64_nat]; dsimp only [sp0]; omega
  have hMixPlaced : Lantern.RISCV64.lantern_get_randao_mix.CodePlaced a.preset (e.layout.mix) s11.mem :=
    hpm.loaded.mix
  have hMixSpan : 60 ≤ e.textBytes := by
    have h0 := hLayout.mixBeforeShort
    have h1 := hLayout.shortBeforeCaller
    have h2 := hLayout.callerBeforeCrypto
    change 60 ≤ e.shortOffset at h0
    change e.shortOffset + 60 ≤ e.entryOffset at h1
    change e.entryOffset + 116 + lantern_sha256_short.shaImageSize ≤ e.textBytes at h2
    omega
  have hMixImg : Lantern.RISCV64.lantern_get_randao_mix.HasImage (mkMixEnv e a.preset m11 s11) a.preset := by
    refine ⟨rfl, rfl, rfl, ?_, rfl, rfl, rfl⟩
    change (ScalarBoard m11 ∧ ∀ q, ramWindowPred q 1 = true → RAMWindow q 1) =
      (ScalarBoard m11 ∧ ∀ q, ramWindowPred q 1 = true → RAMWindow q 1)
    rfl
  have hImgSub : ∀ p, image (mkMixEnv e a.preset m11 s11) p → image e p :=
    fun _ hp => hLayout.mixSubset hp
  have hMixAdm : Admissible (Lantern.Reference.GetRandaoMix.argsList (mixArgs a sp1))
      (Lantern.Reference.GetRandaoMix.spec.stackBound .riscv64 s11.mem (mixArgs a sp1))
      (Lantern.Reference.GetRandaoMix.spec.readable s11.mem (mixArgs a sp1))
      (Lantern.Reference.GetRandaoMix.spec.writable s11.mem (mixArgs a sp1))
      (mkMixEnv e a.preset m11 s11) s11.mem := by
    refine
      { board := ⟨hb11, fun q hq => of_decide_eq_true hq⟩
        view := hag11
        placed := hMixPlaced
        imageRead := fun q hq => by
          apply decide_eq_true
          unfold Within at hq
          have hf60 : Lantern.RISCV64.lantern_get_randao_mix.fetchTextBytes a.preset = 60 := rfl
          rw [hf60] at hq
          change e.base.toNat ≤ q.toNat ∧ q.toNat < e.base.toNat + 60 at hq
          have hb1 := hplaced0.1
          have hb2 := hplaced0.2
          exact ⟨by omega, by omega⟩
        memory := fun _ => rfl
        pc := by
          change s11.pc = (e.layout.mix) + 0#64
          rw [BitVec.add_zero]; exact hpm.pc
        argCount := by simp [Lantern.Reference.GetRandaoMix.argsList]
        argRegs := fun i hi => by
          have hi3 : i < 3 := hi
          rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
          · change s11.reg 10#5 = BitVec.ofNat 64 a.state
            rw [hpm.a0]
          · change s11.reg 11#5 = BitVec.ofNat 64 (sp1 + 48#64).toNat
            rw [hpm.a1]; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (sp1 + 48#64).isLt]
          · change s11.reg 12#5 = BitVec.ofNat 64 (sp1 + 64#64).toNat
            rw [hpm.a2]; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (sp1 + 64#64).isLt]
        argFit := fun x hx => by
          simp only [Lantern.Reference.GetRandaoMix.argsList, mixArgs, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl
          · have hfs := statePrefixFits (m := m) hent; unfold Fits at hfs
            have hpos : 0 < Lantern.Reference.GetRandaoMix.beaconStateMinBytes a.preset := by
              cases a.preset <;> decide
            omega
          · exact (sp1 + 48#64).isLt
          · exact (sp1 + 64#64).isLt
        spAligned := by
          change (s11.reg 2#5).toNat % 16 = 0
          rw [hpm.sp, hsp1_nat]
          dsimp only [sp0] at *; unfold stackBoundVal at hstkBounds; omega
        stackBound := rfl
        stackRAM := by
          change 0x80000000 + 0 ≤ (s11.reg 2#5).toNat ∧ (s11.reg 2#5).toNat ≤ 0x100000000
          rw [hpm.sp, hsp1_nat]; dsimp only [sp0] at *; unfold stackBoundVal at hstkBounds; omega
        raEven := by
          change (s11.reg 1#5).toNat % 2 = 0
          rw [hpm.ra]
          exact pc_mod2_at hcaller hbase8 (by decide) (by decide)
        stackApart := fun q hst_q => by
          exfalso; unfold stack at hst_q
          change (s11.reg 2#5).toNat - 0 ≤ q.toNat ∧ q.toNat < (s11.reg 2#5).toNat at hst_q
          omega
        dataApart := fun q hwr_q => by
          intro him_q
          exact (hadm.stackApart q (hstk64_sub q hwr_q)).1 (hImgSub q him_q)
        stackPerm := fun q hst_q => by
          exfalso; unfold stack at hst_q
          change (s11.reg 2#5).toNat - 0 ≤ q.toNat ∧ q.toNat < (s11.reg 2#5).toNat at hst_q
          omega
        readPerm := fun q hrd_q => by
          change ramWindowPred q 1 = true
          rw [← hcrEq]
          rcases hrd_q with hst_q | hep_q
          · exact hadm.readPerm q (statePrefixReadable (m := m) hent hst_q)
          · exact (hadm.stackPerm q (hstk48_sub q hep_q)).1
        writePerm := fun q hwr_q => by
          have hp := hadm.stackPerm q (hstk64_sub q hwr_q)
          exact ⟨by change ramWindowPred q 1 = true; rw [← hcrEq]; exact hp.1,
                 by change ramWindowPred q 1 = true; rw [← hcwEq]; exact hp.2⟩ }
  exact ⟨hMixEnt, hMixImg, hMixAdm⟩

private theorem mix_step {e : SeedEnv}
    {m : Lantern.Reference.Memory} {a : Args} (hr : RunEnv e m a)
    {m11 : SailMachine} {s11 : CPU}
    (hb11 : ScalarBoard m11) (hag11 : StateAgrees ramWindowPred m11 s11)
    (hpm : PreMixState e m a s11)
    (hnoOvFull : u64At m a.epoch + epochsPerHistoricalVector a.preset < 2 ^ 64) :
    ∃ mMix sMix evsMix,
      ScalarBoard mMix ∧ StateAgrees ramWindowPred mMix sMix ∧
      Lantern.RISCV64.lantern_get_randao_mix.SailWalk ramWindowPred m11 s11 mMix sMix evsMix ∧
      MixExitState e m a sMix ∧
      (∀ w, dataBytes e w evsMix =
        (dataBytes (mkMixEnv e a.preset m11 s11) w evsMix).filter (fun p => !decide (stack e p) && !decide (image e p))) ∧
      calls e evsMix = [] ∧
      stackUse e evsMix ≤ stackBoundVal ∧
      evsMix.length ≤ (match a.preset with | .mainnet => 19 | .minimal => 18) := by
  have hnoOv : u64At m a.epoch + seedLookaheadOffset a.preset < 2 ^ 64 := by
    have hlt := seedLookaheadOffset_lt a.preset
    omega
  have ⟨hfix, hadm, hent⟩ := hr
  rcases hfix with ⟨hLayout, _, _, _, hPlacedEq, _, _, _, _⟩
  have hbase8 := hLayout.callerAligned
  have hcaller := hLayout.callerRAM
  have hplaced0 : RAMWindow e.base e.textBytes := hPlacedEq ▸ hadm.placed
  have hbound : e.bound = stackBoundVal := hadm.stackBound
  have hstkBounds : 0x80000000 + stackBoundVal ≤ (e.cpu.reg 2#5).toNat ∧ (e.cpu.reg 2#5).toNat ≤ 0x100000000 := by
    have h := hadm.stackRAM
    change 0x80000000 + stackBoundVal ≤ (e.cpu.reg 2).toNat ∧ (e.cpu.reg 2).toNat ≤ 0x100000000 at h
    simpa [show (2 : Reg) = 2#5 from rfl] using h
  let sp0 := e.cpu.reg 2#5
  let sp1 := sp0 - 112#64
  have ⟨_, hsp1_nat⟩ := stack_ge_bound hstkBounds
  have h64_nat : (sp1 + 64#64).toNat = sp0.toNat - 112 + 64 := stack_add_toNat hstkBounds 64 (by omega)
  obtain ⟨hMixEnt, hMixImg, hMixAdm⟩ := mixEnv_ready hr hb11 hag11 hpm
  obtain ⟨mMix, sMix, evsMix, hWalkMix, hbMix, hMix13, hMix14, hMix15, hMix16, hMix17⟩ :=
    MixReplay.replay_board (mkMixEnv e a.preset m11 s11) s11.mem (mixArgs a sp1) hMixEnt hMixImg hMixAdm
  have hagMix : StateAgrees ramWindowPred mMix sMix := sailWalk_mix_stateAgrees hWalkMix
  have hEq := (Lantern.RISCV64.lantern_get_randao_mix.equal (mkMixEnv e a.preset m11 s11) s11.mem (mixArgs a sp1) hMixEnt ⟨hMixImg, hMixAdm⟩).2
    ⟨mMix, sMix⟩ (project (mkMixEnv e a.preset m11 s11) sMix evsMix) ⟨evsMix, hWalkMix, rfl⟩
  obtain ⟨hGuarMix, hRetMix⟩ := hEq
  have hstk64_sub : ∀ p, Within (sp1 + 64#64).toNat 32 p → stack e p := fun p hp => by
    unfold Within at hp; rw [h64_nat] at hp
    unfold stack; rw [hbound, show (2 : Reg) = 2#5 from rfl]
    dsimp only [sp0] at *; unfold stackBoundVal at *; omega
  have hmem_pres : ∀ q, ¬Within (sp1 + 64#64).toNat 32 q → sMix.mem q = s11.mem q := fun q hnq =>
    hGuarMix.unchanged q hnq (fun h => h) (by
      intro hst_q
      change (s11.reg 2#5).toNat - 0 ≤ q.toNat ∧ q.toNat < (s11.reg 2#5).toNat at hst_q
      omega)
  have hpcMix : sMix.pc = e.layout.caller + 0x32#64 := by
    have h0 := hRetMix.1
    change sMix.pc = s11.reg 1#5 at h0
    rw [h0, hpm.ra]
  have hspMix : sMix.reg 2#5 = sp1 := by
    have h2 := hRetMix.2 2 (by decide)
    change sMix.reg 2#5 = s11.reg 2#5 at h2
    rw [h2, hpm.sp]
  have hloadMix : CodeLoaded a.preset e.layout sMix.mem :=
    LoadedSeed.of_image_eq hLayout hpm.loaded fun q him =>
      hmem_pres q (fun hw => (hadm.stackApart q (hstk64_sub q hw)).1 him)
  have hslot_ne64 : ∀ (off : Nat), off + 8 ≤ 64 → ∀ j < 8,
      ¬Within (sp1 + 64#64).toNat 32 (sp1 + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
    intro off hoff j hj hw
    unfold Within at hw; rw [h64_nat] at hw
    have ha := stack_add_toNat hstkBounds (off + j) (by omega)
    rw [← bv_ofNat_add off j, ← BitVec.add_assoc] at ha
    rw [ha] at hw; dsimp only [sp0] at *; omega
  have hslot96_ne64 : ∀ j < 8,
      ¬Within (sp1 + 64#64).toNat 32 (sp1 + 96#64 + BitVec.ofNat 64 j) := by
    intro j hj hw
    unfold Within at hw; rw [h64_nat] at hw
    have ha := stack_add_toNat hstkBounds (96 + j) (by omega)
    rw [← bv_ofNat_add 96 j, ← BitVec.add_assoc, show BitVec.ofNat 64 96 = 96#64 from rfl] at ha
    rw [ha] at hw; dsimp only [sp0] at *; omega
  have hslotDom_ne64 : ∀ off < 12,
      ¬Within (sp1 + 64#64).toNat 32 (sp1 + BitVec.ofNat 64 off) := by
    intro off hoff hw
    unfold Within at hw; rw [h64_nat, stack_add_toNat hstkBounds off (by omega)] at hw
    dsimp only [sp0] at *; omega
  have hresMix := hGuarMix.result.2
  have hMixBytes : ∀ j < 32, sMix.mem (sp1 + BitVec.ofNat 64 (64 + j)) =
      m (addr (a.state + Lantern.Reference.GetRandaoMix.randaoMixesOffset a.preset +
        32 * (shiftedEpoch a.preset (u64At m a.epoch) % Lantern.Reference.GetRandaoMix.epochsPerHistoricalVector a.preset) + j)) := by
    intro j hj
    have hj_holds := hresMix ⟨j, by rw [Lantern.Reference.GetRandaoMix.randaoMixBytes_size]; exact hj⟩
    have had_eq : addr ((mixArgs a sp1).out + j) = sp1 + BitVec.ofNat 64 (64 + j) := by
      dsimp only [mixArgs]
      have ha_gj := stack_add_toNat hstkBounds (64 + j) (by omega)
      apply BitVec.eq_of_toNat_eq
      rw [addr_toNat_eq (by dsimp only [sp0] at h64_nat; unfold stackBoundVal at hstkBounds; rw [h64_nat]; omega),
        h64_nat, ha_gj, Nat.add_assoc]
    have hm_ep : u64At s11.mem (sp1 + 48#64).toNat = u64At m a.epoch + seedLookaheadOffset a.preset := by
      rw [hpm.slotEpoch, Nat.mod_eq_of_lt hnoOv]
    have hm_mix_idx :
        (u64At s11.mem (mixArgs a sp1).epoch % Lantern.Reference.GetRandaoMix.epochsPerHistoricalVector a.preset) =
        shiftedEpoch a.preset (u64At m a.epoch) % Lantern.Reference.GetRandaoMix.epochsPerHistoricalVector a.preset := by
      dsimp only [mixArgs]; rw [hm_ep]; rfl
    have hbyte_get := Lantern.Reference.GetRandaoMix.randaoMixBytes_get s11.mem (mixArgs a sp1) ⟨j, hj⟩
    have hbyte_sMix : sMix.mem (sp1 + BitVec.ofNat 64 (64 + j)) =
        (byteAt s11.mem ((mixArgs a sp1).state + Lantern.Reference.GetRandaoMix.randaoMixesOffset a.preset +
          32 * (u64At s11.mem (mixArgs a sp1).epoch % Lantern.Reference.GetRandaoMix.epochsPerHistoricalVector a.preset) + j)).toBitVec := by
      rw [← had_eq]
      exact congrArg UInt8.toBitVec (hj_holds.trans hbyte_get)
    rw [hbyte_sMix, hm_mix_idx]
    change s11.mem _ = m _
    have hsrc_in : Within a.state (Lantern.Reference.GetRandaoMix.beaconStateMinBytes a.preset)
        (addr (a.state + Lantern.Reference.GetRandaoMix.randaoMixesOffset a.preset +
          32 * (shiftedEpoch a.preset (u64At m a.epoch) % Lantern.Reference.GetRandaoMix.epochsPerHistoricalVector a.preset) + j)) := by
      have hVpos : 0 < Lantern.Reference.GetRandaoMix.epochsPerHistoricalVector a.preset := by
        cases a.preset <;> decide
      have hidx_lt := Nat.mod_lt (shiftedEpoch a.preset (u64At m a.epoch)) hVpos
      have hmb : Lantern.Reference.GetRandaoMix.randaoMixesOffset a.preset +
          32 * Lantern.Reference.GetRandaoMix.epochsPerHistoricalVector a.preset ≤
          Lantern.Reference.GetRandaoMix.beaconStateMinBytes a.preset := by cases a.preset <;> decide
      have hfits := statePrefixFits (m := m) hent
      unfold Fits Within at *
      rw [addr_toNat_eq (by omega)]
      omega
    have hns : ¬stack e (addr (a.state + Lantern.Reference.GetRandaoMix.randaoMixesOffset a.preset +
        32 * (shiftedEpoch a.preset (u64At m a.epoch) % Lantern.Reference.GetRandaoMix.epochsPerHistoricalVector a.preset) + j)) :=
      fun hst => (hadm.stackApart _ hst).2.1 (statePrefixReadable (m := m) hent hsrc_in)
    exact hpm.outside _ hns
  have hep_shifted : u64At s11.mem (mixArgs a sp1).epoch = shiftedEpoch a.preset (u64At m a.epoch) := by
    dsimp only [mixArgs]; rw [hpm.slotEpoch, Nat.mod_eq_of_lt hnoOv]; rfl
  have hsrc_in16 : ∀ j < 8, ¬stack e (addr (a.state + Lantern.Reference.GetRandaoMix.randaoMixesOffset a.preset +
      32 * (shiftedEpoch a.preset (u64At m a.epoch) % Lantern.Reference.GetRandaoMix.epochsPerHistoricalVector a.preset) + 16) + BitVec.ofNat 64 j) := by
    intro j hj hst
    have hidx : shiftedEpoch a.preset (u64At m a.epoch) % Lantern.Reference.GetRandaoMix.epochsPerHistoricalVector a.preset <
        Lantern.Reference.GetRandaoMix.epochsPerHistoricalVector a.preset :=
      Nat.mod_lt _ (by cases a.preset <;> decide)
    have hrm : Lantern.Reference.GetRandaoMix.randaoMixesOffset a.preset +
        32 * Lantern.Reference.GetRandaoMix.epochsPerHistoricalVector a.preset ≤
        Lantern.Reference.GetRandaoMix.beaconStateMinBytes a.preset := by
      cases a.preset <;> decide
    have hfitS := statePrefixFits (m := m) hent
    have hlt64 : a.state + Lantern.Reference.GetRandaoMix.randaoMixesOffset a.preset +
        32 * (shiftedEpoch a.preset (u64At m a.epoch) % Lantern.Reference.GetRandaoMix.epochsPerHistoricalVector a.preset) + 16 + j < 2 ^ 64 := by
      unfold Fits at hfitS; omega
    have hadd_eq : addr (a.state + Lantern.Reference.GetRandaoMix.randaoMixesOffset a.preset +
        32 * (shiftedEpoch a.preset (u64At m a.epoch) % Lantern.Reference.GetRandaoMix.epochsPerHistoricalVector a.preset) + 16) + BitVec.ofNat 64 j =
        addr (a.state + Lantern.Reference.GetRandaoMix.randaoMixesOffset a.preset +
          32 * (shiftedEpoch a.preset (u64At m a.epoch) % Lantern.Reference.GetRandaoMix.epochsPerHistoricalVector a.preset) + 16 + j) :=
      addr_add_nat _ j (by omega)
    rw [hadd_eq] at hst
    apply (hadm.stackApart _ hst).2.1
    apply statePrefixReadable (m := m) hent
    unfold Within; rw [addr_toNat_eq hlt64]; omega
  have hsrc_in24 : ∀ j < 8, ¬stack e (addr (a.state + Lantern.Reference.GetRandaoMix.randaoMixesOffset a.preset +
      32 * (shiftedEpoch a.preset (u64At m a.epoch) % Lantern.Reference.GetRandaoMix.epochsPerHistoricalVector a.preset) + 24) + BitVec.ofNat 64 j) := by
    intro j hj hst
    have hidx : shiftedEpoch a.preset (u64At m a.epoch) % Lantern.Reference.GetRandaoMix.epochsPerHistoricalVector a.preset <
        Lantern.Reference.GetRandaoMix.epochsPerHistoricalVector a.preset :=
      Nat.mod_lt _ (by cases a.preset <;> decide)
    have hrm : Lantern.Reference.GetRandaoMix.randaoMixesOffset a.preset +
        32 * Lantern.Reference.GetRandaoMix.epochsPerHistoricalVector a.preset ≤
        Lantern.Reference.GetRandaoMix.beaconStateMinBytes a.preset := by
      cases a.preset <;> decide
    have hfitS := statePrefixFits (m := m) hent
    have hlt64 : a.state + Lantern.Reference.GetRandaoMix.randaoMixesOffset a.preset +
        32 * (shiftedEpoch a.preset (u64At m a.epoch) % Lantern.Reference.GetRandaoMix.epochsPerHistoricalVector a.preset) + 24 + j < 2 ^ 64 := by
      unfold Fits at hfitS; omega
    have hadd_eq : addr (a.state + Lantern.Reference.GetRandaoMix.randaoMixesOffset a.preset +
        32 * (shiftedEpoch a.preset (u64At m a.epoch) % Lantern.Reference.GetRandaoMix.epochsPerHistoricalVector a.preset) + 24) + BitVec.ofNat 64 j =
        addr (a.state + Lantern.Reference.GetRandaoMix.randaoMixesOffset a.preset +
          32 * (shiftedEpoch a.preset (u64At m a.epoch) % Lantern.Reference.GetRandaoMix.epochsPerHistoricalVector a.preset) + 24 + j) :=
      addr_add_nat _ j (by omega)
    rw [hadd_eq] at hst
    apply (hadm.stackApart _ hst).2.1
    apply statePrefixReadable (m := m) hent
    unfold Within; rw [addr_toNat_eq hlt64]; omega
  have hExit : MixExitState e m a sMix :=
    { pc := hpcMix
      sp := hspMix
      a3 := by rw [hMix13, hep_shifted]; rfl
      a4 := by rw [hMix14, hep_shifted]; rfl
      a5 := by rw [hMix15]; exact hpm.args13_17 15 (by decide)
      a6 := by
        rw [hMix16, hep_shifted]
        apply read64Mem_congr_bytes
        intro j hj; exact hpm.outside _ (hsrc_in16 j hj)
      a7 := by
        rw [hMix17, hep_shifted]
        apply read64Mem_congr_bytes
        intro j hj; exact hpm.outside _ (hsrc_in24 j hj)
      pres := fun r hr_mem => by
        have h1 := hRetMix.2 r hr_mem
        change sMix.reg (BitVec.ofNat 5 r) = s11.reg (BitVec.ofNat 5 r) at h1
        rw [h1, hpm.pres r hr_mem]
      loaded := hloadMix
      slotRa := by
        rw [← hpm.slotRa]
        apply read64Mem_congr_bytes
        intro j hj; exact hmem_pres _ (hslot96_ne64 j hj)
      slotOut := by
        rw [← hpm.slotOut]
        apply read64Mem_congr_bytes
        intro j hj; exact hmem_pres _ (hslot_ne64 56 (by omega) j hj)
      slotDom := fun j hj => by
        rw [hmem_pres _ (hslotDom_ne64 j (by omega))]; exact hpm.slotDom j hj
      slotEpLo := fun j hj => by
        rw [hmem_pres _ (hslotDom_ne64 (4 + j) (by omega))]; exact hpm.slotEpLo j hj
      slotEpHi := fun j hj => by
        rw [hmem_pres _ (hslotDom_ne64 (8 + j) (by omega))]; exact hpm.slotEpHi j hj
      slotMix := hMixBytes
      outside := fun q hnq => by
        have hnw : ¬Within (sp1 + 64#64).toNat 32 q := fun hw => hnq (hstk64_sub q hw)
        rw [hmem_pres q hnw]; exact hpm.outside q hnq }
  have heMix_stk : ∀ p, stack (mkMixEnv e a.preset m11 s11) p → stack e p := fun p hp => by
    exfalso; unfold stack at hp
    change (s11.reg 2#5).toNat - 0 ≤ p.toNat ∧ p.toNat < (s11.reg 2#5).toNat at hp; omega
  have hImgSub : ∀ p, image (mkMixEnv e a.preset m11 s11) p → image e p :=
    fun _ hp => hLayout.mixSubset hp
  have hdataMix : ∀ w, dataBytes e w evsMix =
      (dataBytes (mkMixEnv e a.preset m11 s11) w evsMix).filter (fun p => !decide (stack e p) && !decide (image e p)) :=
    fun w => dataBytes_filter_subset e (mkMixEnv e a.preset m11 s11) w evsMix heMix_stk hImgSub
  have hcallsMix : calls e evsMix = [] := by
    have hcl : ∀ c ∈ calls (mkMixEnv e a.preset m11 s11) evsMix, False := fun c hc => by
      have h0 := hGuarMix.calls c hc
      simp [Lantern.Reference.GetRandaoMix.spec] at h0
    have hnil : calls (mkMixEnv e a.preset m11 s11) evsMix = [] := by
      cases hce : calls (mkMixEnv e a.preset m11 s11) evsMix with
      | nil => rfl
      | cons c _ => exact absurd (hce ▸ List.mem_cons_self) (hcl c)
    exact calls_eq_nil_of_other hnil
  have hstkUseMix : stackUse e evsMix ≤ stackBoundVal := by
    apply stackUse_le_of_all
    intro ev hev
    have hsp_ev : (s11.reg 2#5 - ev.sp).toNat ≤ 0 := by
      have hgu : stackUse (mkMixEnv e a.preset m11 s11) evsMix ≤ 0 := hGuarMix.stack
      unfold stackUse at hgu
      have hmem : ((mkMixEnv e a.preset m11 s11).cpu.reg 2 - ev.sp).toNat ∈
          (evsMix.map fun ev => ((mkMixEnv e a.preset m11 s11).cpu.reg 2 - ev.sp).toNat) :=
        List.mem_map.mpr ⟨ev, hev, rfl⟩
      exact Nat.le_trans (mem_le_foldl_max hmem) hgu
    have hdiff0 : ev.sp = s11.reg 2#5 := by
      have h0 : (s11.reg 2#5 - ev.sp).toNat = 0 := Nat.eq_zero_of_le_zero hsp_ev
      have hbv0 : s11.reg 2#5 - ev.sp = 0#64 := BitVec.eq_of_toNat_eq h0
      exact (by rw [← BitVec.sub_add_cancel (s11.reg 2#5) ev.sp, hbv0, BitVec.zero_add] : s11.reg 2#5 = ev.sp).symm
    rw [hdiff0, hpm.sp, show (2 : Reg) = 2#5 from rfl]
    change (sp0 - sp1).toNat ≤ stackBoundVal
    have hdiff : (sp0 - sp1).toNat = 112 := by
      dsimp only [sp1]; rw [BitVec.toNat_sub, hsp1_nat]
      dsimp only [sp0] at *; unfold stackBoundVal at hstkBounds; omega
    rw [hdiff]; unfold stackBoundVal; omega
  exact ⟨mMix, sMix, evsMix, hbMix, hagMix, hWalkMix, hExit, hdataMix, hcallsMix, hstkUseMix, hGuarMix.steps⟩

/-! ### Copy Loop (`0x30..0x4e`) & SHA Setup (`0x50..0x5c`) -/

private def copyPairEvents (base sp1 : Addr) (k : Nat) : List Event :=
  [ { pc := base + BitVec.ofNat 64 (0x32 + 4 * k), sp := sp1,
      accesses := [⟨false, sp1 + BitVec.ofNat 64 (64 + 4 * k), 4⟩], target := none }
  , { pc := base + BitVec.ofNat 64 (0x34 + 4 * k), sp := sp1,
      accesses := [⟨true, sp1 + BitVec.ofNat 64 (12 + 4 * k), 4⟩], target := none } ]

def copyLoopEvents (base sp1 : Addr) : List Event :=
  (List.range 8).flatMap (copyPairEvents base sp1)

def shaSetupEvents (layout : Layout) (sp1 : Addr) : List Event :=
  let base := layout.caller
  [ { pc := base + 0x52#64, sp := sp1, accesses := [], target := none }
  , { pc := base + 0x54#64, sp := sp1, accesses := [], target := none }
  , { pc := base + 0x58#64, sp := sp1, accesses := [⟨true, sp1 + 48#64, 8⟩], target := none }
  , { pc := base + 0x5a#64, sp := sp1, accesses := [], target := none }
  , { pc := base + 0x5c#64, sp := sp1, accesses := [⟨false, sp1 + 56#64, 8⟩], target := none }
  , { pc := base + 0x5e#64, sp := sp1, accesses := [], target := none }
  , { pc := base + 0x62#64, sp := sp1, accesses := [], target := some layout.short } ]

private theorem expectedHalfAt_copy (layout : Layout) (p : Preset) (k : Nat) (hk : k < 8) :
    expectedHalfAt layout p (0x32 + 4 * k) = BitVec.ofNat 16 (0x4286 + 0x10 * k) ∧
    expectedHalfAt layout p (0x34 + 4 * k) = BitVec.ofNat 16 (0xc616 + 0x200 * k) := by
  rw [staticHalf layout p (0x32 + 4 * k) (by omega) (by omega) (by omega),
    staticHalf layout p (0x34 + 4 * k) (by omega) (by omega) (by omega)]
  cases p <;>
  · rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem lwsp_uimm_eq (k : Nat) (hk : k < 8) :
    (BitVec.ofNat 6 (16 + k) +++ 0#2).zeroExtend 64 = BitVec.ofNat 64 (64 + 4 * k) := by
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem swsp_uimm_eq (k : Nat) (hk : k < 8) :
    (BitVec.ofNat 6 (3 + k) +++ 0#2).zeroExtend 64 = BitVec.ofNat 64 (12 + 4 * k) := by
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem rvc_copy_true (k : Nat) (hk : k < 8) :
    isRVC (BitVec.ofNat 16 (0x4286 + 0x10 * k)) = true ∧
    isRVC (BitVec.ofNat 16 (0xc616 + 0x200 * k)) = true := by
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private structure CopyInv (e : SeedEnv)
    (m : Lantern.Reference.Memory) (a : Args) (n : Nat) (s : CPU) : Prop where
  pc : s.pc = e.layout.caller + BitVec.ofNat 64 (0x32 + 4 * n)
  sp : s.reg 2#5 = e.cpu.reg 2#5 - 112#64
  a3 : s.reg 13#5 = BitVec.ofNat 64 (32 * (shiftedEpoch a.preset (u64At m a.epoch) % Lantern.Reference.GetRandaoMix.epochsPerHistoricalVector a.preset))
  a4 : s.reg 14#5 = addr (a.state + Lantern.Reference.GetRandaoMix.randaoMixesOffset a.preset +
    32 * (shiftedEpoch a.preset (u64At m a.epoch) % Lantern.Reference.GetRandaoMix.epochsPerHistoricalVector a.preset))
  a5 : s.reg 15#5 = e.cpu.reg 15#5
  a6 : s.reg 16#5 = read64Mem m (addr (a.state + Lantern.Reference.GetRandaoMix.randaoMixesOffset a.preset +
    32 * (shiftedEpoch a.preset (u64At m a.epoch) % Lantern.Reference.GetRandaoMix.epochsPerHistoricalVector a.preset) + 16))
  a7 : s.reg 17#5 = read64Mem m (addr (a.state + Lantern.Reference.GetRandaoMix.randaoMixesOffset a.preset +
    32 * (shiftedEpoch a.preset (u64At m a.epoch) % Lantern.Reference.GetRandaoMix.epochsPerHistoricalVector a.preset) + 24))
  pres : ∀ r ∈ lp64dPreservedRegs, s.reg (BitVec.ofNat 5 r) =
    if r = 2 then e.cpu.reg 2#5 - 112#64 else e.cpu.reg (BitVec.ofNat 5 r)
  loaded : CodeLoaded a.preset e.layout s.mem
  slotRa : read64Mem s.mem (e.cpu.reg 2#5 - 112#64 + 96#64) = e.cpu.reg 1#5
  slotOut : read64Mem s.mem (e.cpu.reg 2#5 - 112#64 + 56#64) = addr a.out
  slotDom : ∀ j < 4, s.mem (e.cpu.reg 2#5 - 112#64 + BitVec.ofNat 64 j) = m (addr (a.domain_type + j))
  slotEpLo : ∀ j < 4, s.mem (e.cpu.reg 2#5 - 112#64 + BitVec.ofNat 64 (4 + j)) = m (addr (a.epoch + j))
  slotEpHi : ∀ j < 4, s.mem (e.cpu.reg 2#5 - 112#64 + BitVec.ofNat 64 (8 + j)) = m (addr (a.epoch + 4 + j))
  slotSrc : ∀ j < 32, s.mem (e.cpu.reg 2#5 - 112#64 + BitVec.ofNat 64 (64 + j)) =
    m (addr (a.state + Lantern.Reference.GetRandaoMix.randaoMixesOffset a.preset +
      32 * (shiftedEpoch a.preset (u64At m a.epoch) % Lantern.Reference.GetRandaoMix.epochsPerHistoricalVector a.preset) + j))
  slotDst : ∀ i < 4 * n, s.mem (e.cpu.reg 2#5 - 112#64 + BitVec.ofNat 64 (12 + i)) =
    m (addr (a.state + Lantern.Reference.GetRandaoMix.randaoMixesOffset a.preset +
      32 * (shiftedEpoch a.preset (u64At m a.epoch) % Lantern.Reference.GetRandaoMix.epochsPerHistoricalVector a.preset) + i))
  outside : ∀ q, ¬stack e q → s.mem q = m q

private theorem copy_step_k {e : SeedEnv}
    {m : Lantern.Reference.Memory} {a : Args} (hr : RunEnv e m a)
    (k : Nat) (hk : k < 8)
    {mk : SailMachine} {sk : CPU}
    (hbk : ScalarBoard mk) (hagk : StateAgrees ramWindowPred mk sk)
    (hinv : CopyInv e m a k sk) :
    ∃ m' s', ScalarBoard m' ∧ StateAgrees ramWindowPred m' s' ∧
      CopyInv e m a (k + 1) s' ∧
      (∀ mf f tailEvs,
        SailWalk e.layout m' s' mf f tailEvs →
        SailWalk e.layout mk sk mf f
          (copyPairEvents e.layout.caller (e.cpu.reg 2#5 - 112#64) k ++ tailEvs)) := by
  have ⟨hfix, hadm, _⟩ := hr
  rcases hfix with ⟨hLayout, _, _, _, hPlacedEq, _, _, _, _⟩
  have hbase8 := hLayout.callerAligned
  have hcaller := hLayout.callerRAM
  have hplaced0 : RAMWindow e.base e.textBytes := hPlacedEq ▸ hadm.placed
  have hbound : e.bound = stackBoundVal := hadm.stackBound
  have hstkBounds : 0x80000000 + stackBoundVal ≤ (e.cpu.reg 2#5).toNat ∧ (e.cpu.reg 2#5).toNat ≤ 0x100000000 := by
    have h := hadm.stackRAM
    change 0x80000000 + stackBoundVal ≤ (e.cpu.reg 2).toNat ∧ (e.cpu.reg 2).toNat ≤ 0x100000000 at h
    simpa [show (2 : Reg) = 2#5 from rfl] using h
  have hspAl : (e.cpu.reg 2#5).toNat % 16 = 0 := hadm.spAligned
  let sp0 := e.cpu.reg 2#5
  let sp1 := sp0 - 112#64
  have ⟨hle112, _⟩ := stack_ge_bound hstkBounds
  have hne : ∀ off < codeSize, e.layout.caller + BitVec.ofNat 64 off ≠ e.layout.mix ∧
      e.layout.caller + BitVec.ofNat 64 off ≠ e.layout.short := fun _ hoff => hLayout.outsideCallees hoff
  have ⟨hhw_l, hhw_s⟩ := expectedHalfAt_copy e.layout a.preset k hk
  have ⟨hrvc_l, hrvc_s⟩ := rvc_copy_true k hk
  have ⟨hdec_l, _⟩ := dec16_copy mk hbk.misa k hk
  have huimm_l := lwsp_uimm_eq k hk
  have huimm_s := swsp_uimm_eq k hk
  -- Step 1: c.lwsp t0, (64 + 4*k)(sp)
  have hwin_l : RAMWindow (sk.reg 2#5 + (BitVec.ofNat 6 (16 + k) +++ 0#2).zeroExtend 64) 4 := by
    rw [hinv.sp, huimm_l]
    exact stack_win_of_sub hstkBounds (64 + 4 * k) 4 (by omega)
  have hal_l : (sk.reg 2#5 + (BitVec.ofNat 6 (16 + k) +++ 0#2).zeroExtend 64).toNat % 4 = 0 := by
    rw [hinv.sp, huimm_l]
    exact stack_align4_of_sub hstkBounds hspAl (64 + 4 * k) (by omega) (by omega)
  obtain ⟨m1, hs1, hb1, hag1⟩ := step_rvc_lwsp hbk hagk hcaller hbase8 hinv.loaded
    (0x32 + 4 * k) hinv.pc (by change _ ≤ 116; omega) (by omega)
    (BitVec.ofNat 16 (0x4286 + 0x10 * k)) hhw_l hrvc_l
    (BitVec.ofNat 6 (16 + k)) 5#5 hdec_l hwin_l hal_l
  obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = cpuStep sk (i_lwsp (BitVec.ofNat 6 (16 + k))) := ⟨_, rfl⟩
  rw [← hs1_eq] at hag1
  have hs1_pc : s1.pc = e.layout.caller + BitVec.ofNat 64 (0x34 + 4 * k) := by
    rw [hs1_eq, cpuStep, cpuPut_pc]; simp only [cpuAdvance, hinv.pc, BitVec.add_assoc, bv_ofNat_add]
    congr 2; omega
  have hs1_mem : s1.mem = sk.mem := by rw [hs1_eq, cpuStep, cpuPut_mem, cpuAdvance_mem]
  have hs1_load : CodeLoaded a.preset e.layout s1.mem := by rw [hs1_mem]; exact hinv.loaded
  have hs1_t0 : s1.reg 5#5 = (read32Mem sk.mem (sp1 + BitVec.ofNat 64 (64 + 4 * k))).signExtend 64 := by
    rw [hs1_eq, cpuStep, cpuPut_reg_eq _ (by decide), hinv.sp, huimm_l]
  have hs1_reg {r : Reg} (hr5 : r ≠ 5#5) : s1.reg r = sk.reg r := by
    rw [hs1_eq, cpuStep, cpuPut_reg_ne _ 5#5 r hr5]; rfl
  have hev1 : mkEvent sk (i_lwsp (BitVec.ofNat 6 (16 + k))) =
      { pc := e.layout.caller + BitVec.ofNat 64 (0x32 + 4 * k), sp := sp1,
        accesses := [⟨false, sp1 + BitVec.ofNat 64 (64 + 4 * k), 4⟩], target := none } := by
    simp [mkEvent, instrAccesses, hinv.pc, hinv.sp, huimm_l, sp1, sp0]
  -- Step 2: c.swsp t0, (12 + 4*k)(sp)
  have hwin_s : RAMWindow (s1.reg 2#5 + (BitVec.ofNat 6 (3 + k) +++ 0#2).zeroExtend 64) 4 := by
    rw [hs1_reg (by decide), hinv.sp, huimm_s]
    exact stack_win_of_sub hstkBounds (12 + 4 * k) 4 (by omega)
  have hal_s : (s1.reg 2#5 + (BitVec.ofNat 6 (3 + k) +++ 0#2).zeroExtend 64).toNat % 4 = 0 := by
    rw [hs1_reg (by decide), hinv.sp, huimm_s]
    exact stack_align4_of_sub hstkBounds hspAl (12 + 4 * k) (by omega) (by omega)
  have hdec_s' := (dec16_copy m1 hb1.misa k hk).2
  obtain ⟨m2, hs2, hb2, hag2⟩ := step_rvc_swsp hb1 hag1 hcaller hbase8 hs1_load
    (0x34 + 4 * k) hs1_pc (by change _ ≤ 116; omega) (by omega)
    (BitVec.ofNat 16 (0xc616 + 0x200 * k)) hhw_s hrvc_s
    (BitVec.ofNat 6 (3 + k)) 5#5 hdec_s' hwin_s hal_s
  obtain ⟨s2, hs2_eq⟩ : ∃ s2, s2 = cpuStep s1 (i_swsp (BitVec.ofNat 6 (3 + k))) := ⟨_, rfl⟩
  rw [← hs2_eq] at hag2
  have hs2_pc : s2.pc = e.layout.caller + BitVec.ofNat 64 (0x32 + 4 * (k + 1)) := by
    rw [hs2_eq, cpuStep]; simp only [cpuAdvance, hs1_pc, BitVec.add_assoc, bv_ofNat_add]
    congr 2; omega
  have hs2_reg (r : Reg) : s2.reg r = s1.reg r := by rw [hs2_eq, cpuStep]; rfl
  have hs2_mem : s2.mem = store32Mem sk.mem (sp1 + BitVec.ofNat 64 (12 + 4 * k))
      (read32Mem sk.mem (sp1 + BitVec.ofNat 64 (64 + 4 * k))) := by
    rw [hs2_eq, cpuStep, hs1_mem, hs1_reg (by decide), hinv.sp, huimm_s, hs1_t0, setWidth32_signExtend64]
  have hs2_load : CodeLoaded a.preset e.layout s2.mem := by
    rw [hs2_mem]; exact codeLoaded_store32_stack hLayout hbound hadm.stackApart hinv.loaded hstkBounds (12 + 4 * k) (by omega) _
  have hs2_dst : ∀ i < 4 * (k + 1),
      s2.mem (sp1 + BitVec.ofNat 64 (12 + i)) =
        m (addr (a.state + Lantern.Reference.GetRandaoMix.randaoMixesOffset a.preset +
          32 * (shiftedEpoch a.preset (u64At m a.epoch) % Lantern.Reference.GetRandaoMix.epochsPerHistoricalVector a.preset) + i)) := by
    intro i hi
    by_cases hi_old : i < 4 * k
    · rw [hs2_mem, store32Mem_outside_stack_off _ _ (12 + 4 * k) (12 + i) (by omega) (by omega)
        (Or.inl (by omega)) hle112 hstkBounds.2]
      exact hinv.slotDst i hi_old
    · let j := i - 4 * k
      have hj4 : j < 4 := by omega
      have hsrc_nat : (sp1 + BitVec.ofNat 64 (64 + 4 * k)).toNat = sp0.toNat - 112 + (64 + 4 * k) :=
        stack_add_toNat hstkBounds (64 + 4 * k) (by omega)
      have hsrc_fit : Fits (sp1 + BitVec.ofNat 64 (64 + 4 * k)).toNat 4 := by
        unfold Fits; rw [hsrc_nat]; dsimp only [sp0] at *; unfold stackBoundVal at hstkBounds; omega
      have hsrc_eq : addr (sp1 + BitVec.ofNat 64 (64 + 4 * k)).toNat = sp1 + BitVec.ofNat 64 (64 + 4 * k) := by
        apply BitVec.eq_of_toNat_eq; unfold addr
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (sp1 + BitVec.ofNat 64 (64 + 4 * k)).isLt]
      have hsrc_j : addr ((sp1 + BitVec.ofNat 64 (64 + 4 * k)).toNat + j) = sp1 + BitVec.ofNat 64 (64 + i) := by
        rw [← addr_add_nat _ j (by unfold Fits at hsrc_fit; omega), hsrc_eq,
          BitVec.add_assoc, bv_ofNat_add, show 64 + 4 * k + j = 64 + i by omega]
      have hdst_nat : (sp1 + BitVec.ofNat 64 (12 + 4 * k)).toNat = sp0.toNat - 112 + (12 + 4 * k) :=
        stack_add_toNat hstkBounds (12 + 4 * k) (by omega)
      have hdst_fit : Fits (sp1 + BitVec.ofNat 64 (12 + 4 * k)).toNat 4 := by
        unfold Fits; rw [hdst_nat]; dsimp only [sp0] at *; unfold stackBoundVal at hstkBounds; omega
      have hdst_eq : addr (sp1 + BitVec.ofNat 64 (12 + 4 * k)).toNat = sp1 + BitVec.ofNat 64 (12 + 4 * k) := by
        apply BitVec.eq_of_toNat_eq; unfold addr
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (sp1 + BitVec.ofNat 64 (12 + 4 * k)).isLt]
      have hdst_j : sp1 + BitVec.ofNat 64 (12 + i) = addr ((sp1 + BitVec.ofNat 64 (12 + 4 * k)).toNat + j) := by
        rw [← addr_add_nat _ j (by unfold Fits at hdst_fit; omega), hdst_eq,
          BitVec.add_assoc, bv_ofNat_add, show 12 + 4 * k + j = 12 + i by omega]
      rw [hs2_mem, hdst_j]; nth_rw 1 [← hdst_eq]
      rw [store32Mem_byte _ _ _ hdst_fit j hj4]
      nth_rw 1 [← hsrc_eq]
      rw [extractLsb_read32Mem_byte _ _ hsrc_fit j hj4, hsrc_j]
      exact hinv.slotSrc i (by omega)
  have hev2 : mkEvent s1 (i_swsp (BitVec.ofNat 6 (3 + k))) =
      { pc := e.layout.caller + BitVec.ofNat 64 (0x34 + 4 * k), sp := sp1,
        accesses := [⟨true, sp1 + BitVec.ofNat 64 (12 + 4 * k), 4⟩], target := none } := by
    simp [mkEvent, instrAccesses, hs1_pc, hs1_reg (r := 2#5) (by decide), hinv.sp, huimm_s, sp1, sp0]
  have hInvNext : CopyInv e m a (k + 1) s2 :=
    { pc := hs2_pc
      sp := by rw [hs2_reg, hs1_reg (by decide), hinv.sp]
      a3 := by rw [hs2_reg, hs1_reg (by decide), hinv.a3]
      a4 := by rw [hs2_reg, hs1_reg (by decide), hinv.a4]
      a5 := by rw [hs2_reg, hs1_reg (by decide), hinv.a5]
      a6 := by rw [hs2_reg, hs1_reg (by decide), hinv.a6]
      a7 := by rw [hs2_reg, hs1_reg (by decide), hinv.a7]
      pres := fun r hr_mem => by
        by_cases hr2 : r = 2
        · subst hr2; simp only [↓reduceIte]
          rw [hs2_reg, hs1_reg (by decide), hinv.sp]
        · simp only [hr2, ↓reduceIte]
          have hne_r := lp64d_preserved_ne hr_mem hr2
          rw [hs2_reg, hs1_reg hne_r.2.2.2.1]
          simpa [hr2] using hinv.pres r hr_mem
      loaded := hs2_load
      slotRa := by
        rw [hs2_mem, read64Mem_store32Mem_disjoint _ _ (12 + 4 * k) 96 (by omega) (by omega) (Or.inl (by omega)) hle112 hstkBounds.2]
        exact hinv.slotRa
      slotOut := by
        rw [hs2_mem, read64Mem_store32Mem_disjoint _ _ (12 + 4 * k) 56 (by omega) (by omega) (Or.inl (by omega)) hle112 hstkBounds.2]
        exact hinv.slotOut
      slotDom := fun j hj => by
        rw [hs2_mem, store32Mem_outside_stack_off _ _ (12 + 4 * k) j (by omega) (by omega) (Or.inl (by omega)) hle112 hstkBounds.2]
        exact hinv.slotDom j hj
      slotEpLo := fun j hj => by
        rw [hs2_mem, store32Mem_outside_stack_off _ _ (12 + 4 * k) (4 + j) (by omega) (by omega) (Or.inl (by omega)) hle112 hstkBounds.2]
        exact hinv.slotEpLo j hj
      slotEpHi := fun j hj => by
        rw [hs2_mem, store32Mem_outside_stack_off _ _ (12 + 4 * k) (8 + j) (by omega) (by omega) (Or.inl (by omega)) hle112 hstkBounds.2]
        exact hinv.slotEpHi j hj
      slotSrc := fun j hj => by
        rw [hs2_mem, store32Mem_outside_stack_off _ _ (12 + 4 * k) (64 + j) (by omega) (by omega) (Or.inr (by omega)) hle112 hstkBounds.2]
        exact hinv.slotSrc j hj
      slotDst := hs2_dst
      outside := fun q hnq => by
        rw [hs2_mem, store32Mem_outside_stack hbound hstkBounds (12 + 4 * k) (by omega) _ q hnq]
        exact hinv.outside q hnq }
  refine ⟨m2, s2, hb2, hag2, hInvNext, fun mf f tailEvs htail => ?_⟩
  have w2 := SailWalk.step' (by rw [hs1_pc]; exact (hne (0x34 + 4 * k) (by change _ < 116; omega)).1)
    (by rw [hs1_pc]; exact (hne (0x34 + 4 * k) (by change _ < 116; omega)).2) hs2 rfl hs2_eq hag2 htail
  have w1 := SailWalk.step' (by rw [hinv.pc]; exact (hne (0x32 + 4 * k) (by change _ < 116; omega)).1)
    (by rw [hinv.pc]; exact (hne (0x32 + 4 * k) (by change _ < 116; omega)).2) hs1 rfl hs1_eq hag1 w2
  rw [hev1, hev2] at w1
  simpa only [copyPairEvents, List.cons_append, List.nil_append] using w1

private theorem copy_loop_rem {e : SeedEnv}
    {m : Lantern.Reference.Memory} {a : Args} (hr : RunEnv e m a) :
    ∀ (rem k : Nat), rem + k = 8 → ∀ (mk : SailMachine) (sk : CPU),
      ScalarBoard mk → StateAgrees ramWindowPred mk sk → CopyInv e m a k sk →
      ∃ m8 s8, ScalarBoard m8 ∧ StateAgrees ramWindowPred m8 s8 ∧
        CopyInv e m a 8 s8 ∧
        (∀ mf f tailEvs,
          SailWalk e.layout m8 s8 mf f tailEvs →
          SailWalk e.layout mk sk mf f
            (((List.range' k rem).flatMap (copyPairEvents e.layout.caller (e.cpu.reg 2#5 - 112#64))) ++ tailEvs))
  | 0, k, hsum, mk, sk, hb, hag, hinv => by
    have hk8 : k = 8 := by omega
    subst hk8
    exact ⟨mk, sk, hb, hag, hinv, fun _ _ _ ht => by simpa using ht⟩
  | rem + 1, k, hsum, mk, sk, hb, hag, hinv => by
    have hk8 : k < 8 := by omega
    obtain ⟨mk1, sk1, hb1, hag1, hinv1, hstep⟩ := copy_step_k hr k hk8 hb hag hinv
    obtain ⟨m8, s8, hb8, hag8, hinv8, hrest⟩ :=
      copy_loop_rem hr rem (k + 1) (by omega) mk1 sk1 hb1 hag1 hinv1
    refine ⟨m8, s8, hb8, hag8, hinv8, fun mf f tailEvs htail => ?_⟩
    have hwalk := hstep mf f _ (hrest mf f tailEvs htail)
    simp only [List.range'_succ, List.flatMap_cons, List.append_assoc]
    exact hwalk

private structure ShaPreState (e : SeedEnv)
    (m : Lantern.Reference.Memory) (a : Args) (s : CPU) : Prop where
  pc : s.pc = e.layout.short
  ra : s.reg 1#5 = e.layout.caller + 0x66#64
  sp : s.reg 2#5 = e.cpu.reg 2#5 - 112#64
  a0 : s.reg 10#5 = e.cpu.reg 2#5 - 112#64
  a1 : s.reg 11#5 = e.cpu.reg 2#5 - 112#64 + 48#64
  a2 : s.reg 12#5 = addr a.out
  a3 : s.reg 13#5 = BitVec.ofNat 64 (32 * (shiftedEpoch a.preset (u64At m a.epoch) % Lantern.Reference.GetRandaoMix.epochsPerHistoricalVector a.preset))
  a4 : s.reg 14#5 = addr (a.state + Lantern.Reference.GetRandaoMix.randaoMixesOffset a.preset +
    32 * (shiftedEpoch a.preset (u64At m a.epoch) % Lantern.Reference.GetRandaoMix.epochsPerHistoricalVector a.preset))
  a5 : s.reg 15#5 = e.cpu.reg 15#5
  a6 : s.reg 16#5 = read64Mem m (addr (a.state + Lantern.Reference.GetRandaoMix.randaoMixesOffset a.preset +
    32 * (shiftedEpoch a.preset (u64At m a.epoch) % Lantern.Reference.GetRandaoMix.epochsPerHistoricalVector a.preset) + 16))
  a7 : s.reg 17#5 = read64Mem m (addr (a.state + Lantern.Reference.GetRandaoMix.randaoMixesOffset a.preset +
    32 * (shiftedEpoch a.preset (u64At m a.epoch) % Lantern.Reference.GetRandaoMix.epochsPerHistoricalVector a.preset) + 24))
  pres : ∀ r ∈ lp64dPreservedRegs, s.reg (BitVec.ofNat 5 r) =
    if r = 2 then e.cpu.reg 2#5 - 112#64 else e.cpu.reg (BitVec.ofNat 5 r)
  loaded : CodeLoaded a.preset e.layout s.mem
  slotRa : read64Mem s.mem (e.cpu.reg 2#5 - 112#64 + 96#64) = e.cpu.reg 1#5
  msg : bytesAt s.mem (e.cpu.reg 2#5 - 112#64).toNat 44 = seedMsgBytes m a
  count : u64At s.mem (e.cpu.reg 2#5 - 112#64 + 48#64).toNat = 44
  outside : ∀ q, ¬stack e q → s.mem q = m q

private theorem eval_copy_and_sha_setup {e : SeedEnv}
    {m : Lantern.Reference.Memory} {a : Args} (hr : RunEnv e m a)
    {mMix : SailMachine} {sMix : CPU}
    (hbMix : ScalarBoard mMix) (hagMix : StateAgrees ramWindowPred mMix sMix)
    (hmix : MixExitState e m a sMix) :
    ∃ mPre sPre, ScalarBoard mPre ∧ StateAgrees ramWindowPred mPre sPre ∧
      ShaPreState e m a sPre ∧
      (∀ mf f tailEvs,
        SailWalk e.layout mPre sPre mf f tailEvs →
        SailWalk e.layout mMix sMix mf f
          ((copyLoopEvents e.layout.caller (e.cpu.reg 2#5 - 112#64) ++ shaSetupEvents e.layout (e.cpu.reg 2#5 - 112#64)) ++ tailEvs)) := by
  have ⟨hfix, hadm, _⟩ := hr
  rcases hfix with ⟨hLayout, _, _, _, hPlacedEq, _, _, _, _⟩
  have hbase8 := hLayout.callerAligned
  have hcaller := hLayout.callerRAM
  have hplaced0 : RAMWindow e.base e.textBytes := hPlacedEq ▸ hadm.placed
  have hstkBounds : 0x80000000 + stackBoundVal ≤ (e.cpu.reg 2#5).toNat ∧ (e.cpu.reg 2#5).toNat ≤ 0x100000000 := by
    have h := hadm.stackRAM
    change 0x80000000 + stackBoundVal ≤ (e.cpu.reg 2).toNat ∧ (e.cpu.reg 2).toNat ≤ 0x100000000 at h
    simpa [show (2 : Reg) = 2#5 from rfl] using h
  have hspAl : (e.cpu.reg 2#5).toNat % 16 = 0 := hadm.spAligned
  let sp0 := e.cpu.reg 2#5
  let sp1 := sp0 - 112#64
  have ⟨hle112, hsp1_nat⟩ := stack_ge_bound hstkBounds
  have hbound : e.bound = stackBoundVal := hadm.stackBound
  have hne : ∀ off < codeSize, e.layout.caller + BitVec.ofNat 64 off ≠ e.layout.mix ∧
      e.layout.caller + BitVec.ofNat 64 off ≠ e.layout.short := fun _ hoff => hLayout.outsideCallees hoff
  have hInv0 : CopyInv e m a 0 sMix :=
    { pc := hmix.pc
      sp := hmix.sp
      a3 := hmix.a3
      a4 := hmix.a4
      a5 := hmix.a5
      a6 := hmix.a6
      a7 := hmix.a7
      pres := hmix.pres
      loaded := hmix.loaded
      slotRa := hmix.slotRa
      slotOut := hmix.slotOut
      slotDom := hmix.slotDom
      slotEpLo := hmix.slotEpLo
      slotEpHi := hmix.slotEpHi
      slotSrc := hmix.slotMix
      slotDst := fun _ hi => absurd hi (by omega)
      outside := hmix.outside }
  obtain ⟨m8, s8, hb8, hag8, hinv8, hcopy⟩ := copy_loop_rem hr 8 0 rfl mMix sMix hbMix hagMix hInv0
  have hs8_pc : s8.pc = e.layout.caller + 0x52#64 := hinv8.pc

  -- 0x52: i_50 (c.mv a0, sp)
  have hhw50 : expectedHalfAt e.layout a.preset 0x52 = 0x850a#16 := by
    rw [staticHalf e.layout a.preset 0x52 (by decide) (by decide) (by decide)]
    cases a.preset <;> decide
  have hexec50 : (executeSupported (.Make_instruction_R (.RTYPE (.Regidx 2#5, .Regidx 0#5, .Regidx 10#5, .ADD)))).run
        (setNextPC m8 (cpuAdvance s8 2).pc) =
      .ok (.Retire_Success ())
        (writeGpr (setNextPC m8 (cpuAdvance s8 2).pc) 10#5 (s8.reg 2#5)) := by
    have he := exec_RTYPE (setNextPC m8 (cpuAdvance s8 2).pc) s8 (hag8.regs.next _) 2#5 0#5 10#5 .ADD
    simpa only [show s8.reg 0#5 = 0#64 from rfl, BitVec.zero_add] using he
  obtain ⟨m9, hs9, hb9, hag9⟩ := step_rvc_gpr hb8 hag8 hcaller hbase8 hinv8.loaded 0x52 hs8_pc (by decide) (by decide)
    0x850a#16 hhw50 (by decide) i_50 (dec16_part2 m8 hb8.misa).1
    (.Make_instruction_R (.RTYPE (.Regidx 2#5, .Regidx 0#5, .Regidx 10#5, .ADD))) 10#5 (s8.reg 2#5) rfl hexec50 rfl
  obtain ⟨s9, hs9_eq⟩ : ∃ s9, s9 = cpuStep s8 i_50 := ⟨_, rfl⟩
  rw [← hs9_eq] at hag9
  have hs9_pc : s9.pc = e.layout.caller + 0x54#64 := by rw [hs9_eq, cpuStep, cpuPut_pc]; simp [cpuAdvance, hs8_pc, BitVec.add_assoc]
  have hs9_mem : s9.mem = s8.mem := by rw [hs9_eq, cpuStep, cpuPut_mem, cpuAdvance_mem]
  have hs9_load : CodeLoaded a.preset e.layout s9.mem := by rw [hs9_mem]; exact hinv8.loaded
  have hs9_a0 : s9.reg 10#5 = sp1 := by rw [hs9_eq, cpuStep, cpuPut_reg_eq _ (by decide), hinv8.sp]
  have hs9_reg {r : Reg} (hr10 : r ≠ 10#5) : s9.reg r = s8.reg r := by
    rw [hs9_eq, cpuStep, cpuPut_reg_ne _ 10#5 r hr10]; rfl
  have hev9 : mkEvent s8 i_50 = { pc := e.layout.caller + 0x52#64, sp := sp1, accesses := [], target := none } := by
    simp [mkEvent, instrAccesses, hs8_pc, hinv8.sp, sp1, sp0]

  -- 0x54: i_52 (addi a1, zero, 44)
  have hw52 : expectedWordAt e.layout a.preset 0x54 = 0x02c00593#32 := by
    rw [staticWord e.layout a.preset 0x54 (by decide) (by decide) (by decide)]
    cases a.preset <;> decide
  have hnr52 : isRVC (expectedHalfAt e.layout a.preset 0x54) = false := by
    rw [staticHalf e.layout a.preset 0x54 (by decide) (by decide) (by decide)]
    cases a.preset <;> decide
  have hexec52 := exec_ITYPE (setNextPC m9 (cpuAdvance s9 4).pc) s9 (hag9.regs.next _) 44#12 0#5 11#5 .ADDI
  obtain ⟨m10, hs10, hb10, hag10⟩ := step_base_gpr hb9 hag9 hcaller hbase8 hs9_load 0x54 hs9_pc (by decide) (by decide)
    0x02c00593#32 hw52 hnr52 i_52 (dec32_calls m9 hb9.privilege hb9.security).2.2.1 11#5 _ hexec52 rfl
  obtain ⟨s10, hs10_eq⟩ : ∃ s10, s10 = cpuStep s9 i_52 := ⟨_, rfl⟩
  rw [← hs10_eq] at hag10
  have hs10_pc : s10.pc = e.layout.caller + 0x58#64 := by rw [hs10_eq, cpuStep, cpuPut_pc]; simp [cpuAdvance, hs9_pc, BitVec.add_assoc]
  have hs10_mem : s10.mem = s8.mem := by rw [hs10_eq, cpuStep, cpuPut_mem, cpuAdvance_mem, hs9_mem]
  have hs10_load : CodeLoaded a.preset e.layout s10.mem := by rw [hs10_mem]; exact hinv8.loaded
  have hs10_a1 : s10.reg 11#5 = 44#64 := by
    rw [hs10_eq, cpuStep, cpuPut_reg_eq _ (by decide), show s9.reg 0#5 = 0#64 from rfl]; decide
  have hs10_reg {r : Reg} (hr11 : r ≠ 11#5) : s10.reg r = s9.reg r := by
    rw [hs10_eq, cpuStep, cpuPut_reg_ne _ 11#5 r hr11]; rfl
  have hev10 : mkEvent s9 i_52 = { pc := e.layout.caller + 0x54#64, sp := sp1, accesses := [], target := none } := by
    simp [mkEvent, instrAccesses, hs9_pc, hs9_reg (r := 2#5) (by decide), hinv8.sp, sp1, sp0]

  -- At 0x58, store the eight-byte little-endian count in the retired mix-epoch slot.
  have hs10_sp : s10.reg 2#5 = sp1 := by
    rw [hs10_reg (by decide), hs9_reg (by decide), hinv8.sp]
  have hStoreBytes : expectedHalfAt e.layout a.preset 0x58 = 0xf82e#16 := by
    rw [staticHalf e.layout a.preset 0x58 (by decide) (by decide) (by decide)]
    cases a.preset <;> decide
  have h48Nat : (sp1 + 48#64).toNat = sp0.toNat - 112 + 48 :=
    stack_add_toNat hstkBounds 48 (by decide)
  have h48Fit : Fits (sp1 + 48#64).toNat 8 := by
    unfold Fits
    rw [h48Nat]
    have hh := hstkBounds.2
    change sp0.toNat ≤ 0x100000000 at hh
    omega
  have hAddrLen : addr (sp1 + 48#64).toNat = sp1 + 48#64 := by
    apply BitVec.eq_of_toNat_eq
    exact addr_toNat_eq (sp1 + 48#64).isLt
  have hwin48 : RAMWindow (s10.reg 2#5 + (6#6 +++ 0#3).zeroExtend 64) 8 := by
    rw [hs10_sp]
    exact stack_win_of_sub hstkBounds 48 8 (by decide)
  have hal48 : (s10.reg 2#5 + (6#6 +++ 0#3).zeroExtend 64).toNat % 8 = 0 := by
    rw [hs10_sp]
    exact stack_align8_of_sub hstkBounds hspAl 48 (by decide) (by decide)
  obtain ⟨mLen, hStepLen, hbLen, hagLen⟩ := step_rvc_sdsp hb10 hag10 hcaller hbase8 hs10_load
    0x58 hs10_pc (by decide) (by decide) 0xf82e#16 hStoreBytes (by decide) 6#6 11#5
    (decodeLengthStore m10 hb10.misa) hwin48 hal48
  let sLen := cpuStep s10 seedStoreLength
  change StateAgrees ramWindowPred mLen sLen at hagLen
  let lengthMem := store64Mem s8.mem (sp1 + 48#64) 44#64
  have hsLen_mem : sLen.mem = lengthMem := by
    dsimp only [sLen, seedStoreLength, cpuStep, lengthMem]
    rw [hs10_mem, hs10_sp, hs10_a1]
    rfl
  have hLenPres (off : Nat) (hoff : off < 48) :
      lengthMem (sp1 + BitVec.ofNat 64 off) = s8.mem (sp1 + BitVec.ofNat 64 off) := by
    have hNot : ¬Within (sp1 + 48#64).toNat 8 (sp1 + BitVec.ofNat 64 off) := by
      unfold Within
      rw [h48Nat, stack_add_toNat hstkBounds off (by omega)]
      change ¬(sp0.toNat - 112 + 48 ≤ sp0.toNat - 112 + off ∧
        _ < sp0.toNat - 112 + 48 + 8)
      omega
    unfold lengthMem
    nth_rw 1 [← hAddrLen]
    exact store64Mem_outside _ _ _ h48Fit _ hNot
  have hLenLoaded : CodeLoaded a.preset e.layout sLen.mem := by
    rw [hsLen_mem]
    exact codeLoaded_store64_stack hLayout hbound hadm.stackApart hinv8.loaded hstkBounds 48 (by decide) _
  have hsLen_pc : sLen.pc = e.layout.caller + 0x5a#64 := by
    simp [sLen, cpuStep, cpuAdvance, hs10_pc, BitVec.add_assoc]
  have hLenEv : mkEvent s10 seedStoreLength =
      { pc := e.layout.caller + 0x58#64, sp := sp1, accesses := [⟨true, sp1 + 48#64, 8⟩], target := none } := by
    simp [mkEvent, instrAccesses, hs10_pc, hs10_sp]
  -- At 0x5a, replace a1's count value with the aligned address of the count.
  have hPtrBytes : expectedHalfAt e.layout a.preset 0x5a = 0x180c#16 := by
    rw [staticHalf e.layout a.preset 0x5a (by decide) (by decide) (by decide)]
    cases a.preset <;> decide
  have hPtrExpand : (executeSupported i_24).run (setNextPC mLen (cpuAdvance sLen 2).pc) =
      .ok (.ExecuteAs (.Make_instruction_I
        (.ITYPE (48#12, .Regidx 2#5, .Regidx 11#5, .ADDI))))
        (setNextPC mLen (cpuAdvance sLen 2).pc) := rfl
  have hPtrExec := exec_ITYPE (setNextPC mLen (cpuAdvance sLen 2).pc) sLen
    (hagLen.regs.next _) 48#12 2#5 11#5 .ADDI
  obtain ⟨mPtr, hStepPtr, hbPtr, hagPtr⟩ := step_rvc_gpr hbLen hagLen hcaller hbase8 hLenLoaded
    0x5a hsLen_pc (by decide) (by decide) 0x180c#16 hPtrBytes (by decide) i_24
    (dec16_part1 mLen hbLen.misa).2.2.2.2.2.2.2.2.2.2.1 _ 11#5 _ hPtrExpand hPtrExec rfl
  let sPtr := cpuStep sLen i_24
  change StateAgrees ramWindowPred mPtr sPtr at hagPtr
  have hsPtr_pc : sPtr.pc = e.layout.caller + 0x5c#64 := by
    simp [sPtr, cpuStep, cpuPut_pc, cpuAdvance, hsLen_pc, BitVec.add_assoc]
  have hsPtr_mem : sPtr.mem = lengthMem := hsLen_mem
  have hsPtr_loaded : CodeLoaded a.preset e.layout sPtr.mem := hLenLoaded
  have hsPtr_reg {r : Reg} (hne : r ≠ 11#5) : sPtr.reg r = s10.reg r :=
    cpuPut_reg_ne (cpuAdvance sLen 2) 11#5 r hne _
  have hsPtr_sp : sPtr.reg 2#5 = sp1 := (hsPtr_reg (by decide)).trans hs10_sp
  have hsPtr_a1 : sPtr.reg 11#5 = sp1 + 48#64 := by
    change (cpuPut (cpuAdvance sLen 2) 11#5 (s10.reg 2#5 + 48#64)).reg 11#5 = _
    rw [cpuPut_reg_eq _ (by decide), hs10_sp]
  have hPtrEv : mkEvent sLen i_24 =
      { pc := e.layout.caller + 0x5a#64, sp := sp1, accesses := [], target := none } := by
    change ({ pc := sLen.pc, sp := s10.reg 2#5, accesses := [], target := none } : Event) = _
    rw [hsLen_pc, hs10_sp]

  -- 0x5c: i_56 (c.ldsp a2, 56(sp))
  have hhw56 : expectedHalfAt e.layout a.preset 0x5c = 0x7662#16 := by
    rw [staticHalf e.layout a.preset 0x5c (by decide) (by decide) (by decide)]
    cases a.preset <;> decide
  have hwin56 : RAMWindow (sPtr.reg 2#5 + (7#6 +++ 0#3).zeroExtend 64) 8 := by
    rw [hsPtr_sp,
      show (7#6 +++ 0#3 : BitVec 9).zeroExtend 64 = 56#64 from by decide]
    exact stack_win_of_sub hstkBounds 56 8 (by omega)
  have hal56 : (sPtr.reg 2#5 + (7#6 +++ 0#3).zeroExtend 64).toNat % 8 = 0 := by
    rw [hsPtr_sp,
      show (7#6 +++ 0#3 : BitVec 9).zeroExtend 64 = 56#64 from by decide]
    exact stack_align8_of_sub hstkBounds hspAl 56 (by omega) (by decide)
  obtain ⟨m11, hs11, hb11, hag11⟩ := step_rvc_ldsp hbPtr hagPtr hcaller hbase8 hsPtr_loaded 0x5c hsPtr_pc (by decide) (by decide)
    0x7662#16 hhw56 (by decide) 7#6 12#5 (dec16_part2 mPtr hbPtr.misa).2.1 hwin56 hal56
  obtain ⟨s11, hs11_eq⟩ : ∃ s11, s11 = cpuStep sPtr i_56 := ⟨_, rfl⟩
  rw [← hs11_eq] at hag11
  have hs11_pc : s11.pc = e.layout.caller + 0x5e#64 := by rw [hs11_eq, cpuStep, cpuPut_pc]; simp [cpuAdvance, hsPtr_pc, BitVec.add_assoc]
  have hs11_mem : s11.mem = lengthMem := by rw [hs11_eq, cpuStep, cpuPut_mem, cpuAdvance_mem, hsPtr_mem]
  have hs11_load : CodeLoaded a.preset e.layout s11.mem := by rw [hs11_mem, ← hsPtr_mem]; exact hsPtr_loaded
  have hs11_a2 : s11.reg 12#5 = addr a.out := by
    rw [hs11_eq, cpuStep, cpuPut_reg_eq _ (by decide), hsPtr_mem, hsPtr_sp,
      show (7#6 +++ 0#3 : BitVec 9).zeroExtend 64 = 56#64 from by decide]
    exact (read64Mem_store64Mem_disjoint s8.mem sp0 48 56 (by decide) (by decide)
      (Or.inl (by decide)) hle112 hstkBounds.2 44#64).trans hinv8.slotOut
  have hs11_reg {r : Reg} (hr12 : r ≠ 12#5) : s11.reg r = sPtr.reg r := by
    rw [hs11_eq, cpuStep, cpuPut_reg_ne _ 12#5 r hr12]; rfl
  have hev11 : mkEvent sPtr i_56 = { pc := e.layout.caller + 0x5c#64, sp := sp1, accesses := [⟨false, sp1 + 56#64, 8⟩], target := none } := by
    simp [mkEvent, instrAccesses, hsPtr_pc, hsPtr_sp, sp1, sp0]

  -- The linked AUIPC starts the signed SHA call.
  let disp := e.layout.shortDisp
  let upperInst := seedAuipc disp
  let lowerInst := seedJalr disp
  have hw28 : expectedWordAt e.layout a.preset 0x5e = callUpper disp :=
    (linkedCallWords e.layout a.preset).2.2.1
  have hnr28 := fullWidth hw28 (callUpper_tag disp)
  have hexec28 := run_UTYPE_AUIPC (setNextPC m11 (cpuAdvance s11 4).pc) s11
    (hag11.regs.next _) 1#5 (relocationHigh disp)
  obtain ⟨m12, hs12, hb12, hag12⟩ := step_base_gpr hb11 hag11 hcaller hbase8 hs11_load
    0x5e hs11_pc (by decide) (by decide) (callUpper disp) hw28 hnr28 upperInst
    (callWordsDecode disp m11 hb11).1 1#5 _ hexec28 rfl
  obtain ⟨s12, hs12_eq⟩ : ∃ s12, s12 = cpuStep s11 upperInst := ⟨_, rfl⟩
  rw [← hs12_eq] at hag12
  have hs12_pc : s12.pc = e.layout.caller + 0x62#64 := by
    rw [hs12_eq]; dsimp only [upperInst, seedAuipc, cpuStep]; rw [cpuPut_pc]
    simp [cpuAdvance, hs11_pc, BitVec.add_assoc]
  have hs12_mem : s12.mem = lengthMem := by
    rw [hs12_eq]; dsimp only [upperInst, seedAuipc, cpuStep]; rw [cpuPut_mem, cpuAdvance_mem, hs11_mem]
  have hs12_load : CodeLoaded a.preset e.layout s12.mem := by rw [hs12_mem, ← hs11_mem]; exact hs11_load
  have hs12_ra : s12.reg 1#5 =
      e.layout.caller + 0x5e#64 + (relocationHigh disp ++ 0#12).signExtend 64 := by
    rw [hs12_eq]; dsimp only [upperInst, seedAuipc, cpuStep]; rw [cpuPut_reg_eq _ (by decide), hs11_pc]
  have hs12_reg {r : Reg} (hr1 : r ≠ 1#5) : s12.reg r = s11.reg r := by
    rw [hs12_eq]; dsimp only [upperInst, seedAuipc, cpuStep]; rw [cpuPut_reg_ne _ 1#5 r hr1]; rfl
  have hev12 : mkEvent s11 upperInst =
      { pc := e.layout.caller + 0x5e#64, sp := sp1, accesses := [], target := none } := by
    simp [mkEvent, upperInst, instrAccesses, hs11_pc, hs11_reg (r := 2#5) (by decide), hsPtr_sp]

  -- The unrelaxed JALR uses the signed low 12 bits and returns to caller + 0x66.
  have hw2c : expectedWordAt e.layout a.preset 0x62 = callLower disp :=
    (linkedCallWords e.layout a.preset).2.2.2
  have hnr2c := fullWidth hw2c (callLower_tag disp)
  have hSumSha : s12.reg 1#5 + (relocationLow disp).signExtend 64 = e.layout.short := by
    rw [hs12_ra, BitVec.add_assoc]
    change e.layout.caller + 0x5e#64 + signedDisplacement e.layout.shortDisp = e.layout.short
    rw [hLayout.shortSigned]
    unfold Layout.shortDisp
    bv_omega
  have ht2_sha : (s12.reg 1#5 + (relocationLow disp).signExtend 64).toNat % 2 = 0 := by
    rw [hSumSha]
    have h := hLayout.shortAligned
    omega
  obtain ⟨m13, hs13, hb13, hag13⟩ := step_jalr_at hb12 hag12 hcaller hbase8 hs12_load
    0x62 hs12_pc (by decide) (by decide) (callLower disp) hw2c hnr2c
    (relocationLow disp) 1#5 1#5 (callWordsDecode disp m12 hb12).2 ht2_sha
  obtain ⟨s13, hs13_eq⟩ : ∃ s13, s13 = cpuStep s12 lowerInst := ⟨_, rfl⟩
  rw [← hs13_eq] at hag13
  have hs13_pc : s13.pc = e.layout.short := by
    rw [hs13_eq]; dsimp only [lowerInst, seedJalr, cpuStep]; rw [and_not_one_eq_self _ ht2_sha, hSumSha, cpuPut_pc]
  have hs13_mem : s13.mem = lengthMem := by rw [hs13_eq]; dsimp only [lowerInst, seedJalr, cpuStep]; rw [cpuPut_mem, hs12_mem]
  have hs13_ra : s13.reg 1#5 = e.layout.caller + 0x66#64 := by
    rw [hs13_eq]; dsimp only [lowerInst, seedJalr, cpuStep]; rw [cpuPut_reg_eq _ (by decide), cpuAdvance, hs12_pc, BitVec.add_assoc]; rfl
  have hs13_reg {r : Reg} (hr1 : r ≠ 1#5) : s13.reg r = s12.reg r := by
    rw [hs13_eq]; dsimp only [lowerInst, seedJalr, cpuStep]; rw [cpuPut_reg_ne _ 1#5 r hr1]; rfl
  have hev13 : mkEvent s12 lowerInst = { pc := e.layout.caller + 0x62#64, sp := sp1, accesses := [], target := some (e.layout.short) } := by
    have hsp12 : s12.reg 2#5 = sp1 := by
      rw [hs12_reg (by decide), hs11_reg (by decide), hsPtr_sp]
    have htarg : (s12.reg 1#5 + (relocationLow disp).signExtend 64) &&& (~~~1#64) = e.layout.short := by
      rw [and_not_one_eq_self _ ht2_sha, hSumSha]
    have h := htarg
    simp only [mkEvent, lowerInst, instrAccesses, hs12_pc, hsp12, h]

  have hmsg : bytesAt s13.mem sp1.toNat 44 = seedMsgBytes m a := by
    rw [hs13_mem]
    apply seedMsgBytes_eq_bytesAt_msg m lengthMem a sp1.toNat
    · intro j hj
      have had : addr (sp1.toNat + j) = sp1 + BitVec.ofNat 64 j := by
        have hsp1_eq : addr sp1.toNat = sp1 := by
          apply BitVec.eq_of_toNat_eq; unfold addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt sp1.isLt]
        rw [← addr_add_nat sp1.toNat j (by rw [hsp1_nat]; dsimp only [sp0] at *; unfold stackBoundVal at hstkBounds; omega), hsp1_eq]
      change UInt8.ofBitVec (lengthMem (addr (sp1.toNat + j))) = UInt8.ofBitVec (m (addr (a.domain_type + j)))
      rw [had, hLenPres j (by omega), hinv8.slotDom j hj]
    · intro j hj
      have had : addr (sp1.toNat + 4 + j) = sp1 + BitVec.ofNat 64 (4 + j) := by
        have hsp1_eq : addr sp1.toNat = sp1 := by
          apply BitVec.eq_of_toNat_eq; unfold addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt sp1.isLt]
        rw [Nat.add_assoc, ← addr_add_nat sp1.toNat (4 + j) (by rw [hsp1_nat]; dsimp only [sp0] at *; unfold stackBoundVal at hstkBounds; omega), hsp1_eq]
      change UInt8.ofBitVec (lengthMem (addr (sp1.toNat + 4 + j))) = UInt8.ofBitVec (m (addr (a.epoch + j)))
      rw [had, hLenPres _ (by omega)]
      by_cases hj4 : j < 4
      · exact congrArg UInt8.ofBitVec (hinv8.slotEpLo j hj4)
      · have hjj : 4 + j = 8 + (j - 4) := by omega
        have hj4' : j - 4 < 4 := by omega
        have h8j : a.epoch + j = a.epoch + 4 + (j - 4) := by omega
        rw [hjj, h8j]
        exact congrArg UInt8.ofBitVec (hinv8.slotEpHi (j - 4) hj4')
    · intro j hj
      have had : addr (sp1.toNat + 12 + j) = sp1 + BitVec.ofNat 64 (12 + j) := by
        have hsp1_eq : addr sp1.toNat = sp1 := by
          apply BitVec.eq_of_toNat_eq; unfold addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt sp1.isLt]
        rw [Nat.add_assoc, ← addr_add_nat sp1.toNat (12 + j) (by rw [hsp1_nat]; dsimp only [sp0] at *; unfold stackBoundVal at hstkBounds; omega), hsp1_eq]
      change UInt8.ofBitVec (lengthMem (addr (sp1.toNat + 12 + j))) = _
      rw [had, hLenPres _ (by omega), hinv8.slotDst j (by omega)]
      rfl

  have hShaPre : ShaPreState e m a s13 :=
    { pc := hs13_pc
      ra := hs13_ra
      sp := by
        rw [hs13_reg (r := 2#5) (by decide), hs12_reg (r := 2#5) (by decide),
          hs11_reg (r := 2#5) (by decide), hsPtr_reg (r := 2#5) (by decide),
          hs10_reg (r := 2#5) (by decide), hs9_reg (r := 2#5) (by decide), hinv8.sp]
      a0 := by
        rw [hs13_reg (r := 10#5) (by decide), hs12_reg (r := 10#5) (by decide),
          hs11_reg (r := 10#5) (by decide), hsPtr_reg (r := 10#5) (by decide), hs10_reg (r := 10#5) (by decide), hs9_a0]
      a1 := by
        rw [hs13_reg (r := 11#5) (by decide), hs12_reg (r := 11#5) (by decide),
          hs11_reg (r := 11#5) (by decide), hsPtr_a1]
      a2 := by
        rw [hs13_reg (r := 12#5) (by decide), hs12_reg (r := 12#5) (by decide), hs11_a2]
      a3 := by
        rw [hs13_reg (r := 13#5) (by decide), hs12_reg (r := 13#5) (by decide),
          hs11_reg (r := 13#5) (by decide), hsPtr_reg (r := 13#5) (by decide), hs10_reg (r := 13#5) (by decide),
          hs9_reg (r := 13#5) (by decide), hinv8.a3]
      a4 := by
        rw [hs13_reg (r := 14#5) (by decide), hs12_reg (r := 14#5) (by decide),
          hs11_reg (r := 14#5) (by decide), hsPtr_reg (r := 14#5) (by decide), hs10_reg (r := 14#5) (by decide),
          hs9_reg (r := 14#5) (by decide), hinv8.a4]
      a5 := by
        rw [hs13_reg (r := 15#5) (by decide), hs12_reg (r := 15#5) (by decide),
          hs11_reg (r := 15#5) (by decide), hsPtr_reg (r := 15#5) (by decide), hs10_reg (r := 15#5) (by decide),
          hs9_reg (r := 15#5) (by decide), hinv8.a5]
      a6 := by
        rw [hs13_reg (r := 16#5) (by decide), hs12_reg (r := 16#5) (by decide),
          hs11_reg (r := 16#5) (by decide), hsPtr_reg (r := 16#5) (by decide), hs10_reg (r := 16#5) (by decide),
          hs9_reg (r := 16#5) (by decide), hinv8.a6]
      a7 := by
        rw [hs13_reg (r := 17#5) (by decide), hs12_reg (r := 17#5) (by decide),
          hs11_reg (r := 17#5) (by decide), hsPtr_reg (r := 17#5) (by decide), hs10_reg (r := 17#5) (by decide),
          hs9_reg (r := 17#5) (by decide), hinv8.a7]
      pres := fun r hr_mem => by
        by_cases hr2 : r = 2
        · subst hr2; simp only [↓reduceIte]
          rw [hs13_reg (r := 2#5) (by decide), hs12_reg (r := 2#5) (by decide),
            hs11_reg (r := 2#5) (by decide), hsPtr_reg (r := 2#5) (by decide),
            hs10_reg (r := 2#5) (by decide), hs9_reg (r := 2#5) (by decide), hinv8.sp]
        · simp only [hr2, ↓reduceIte]
          have hne_r := lp64d_preserved_ne hr_mem hr2
          rw [hs13_reg hne_r.2.1, hs12_reg hne_r.2.1, hs11_reg hne_r.2.2.2.2.2.2.2.1,
            hsPtr_reg hne_r.2.2.2.2.2.2.1, hs10_reg hne_r.2.2.2.2.2.2.1, hs9_reg hne_r.2.2.2.2.2.1]
          simpa [hr2] using hinv8.pres r hr_mem
      loaded := by rw [hs13_mem, ← hs11_mem]; exact hs11_load
      slotRa := by
        rw [hs13_mem]
        exact (read64Mem_store64Mem_disjoint s8.mem sp0 48 96 (by decide) (by decide)
          (Or.inl (by decide)) hle112 hstkBounds.2 44#64).trans hinv8.slotRa
      msg := hmsg
      count := by
        rw [hs13_mem]
        dsimp only [lengthMem]
        nth_rw 1 [← hAddrLen]
        exact u64At_store64Mem _ _ _ h48Fit
      outside := fun q hnq => by
        rw [hs13_mem]
        dsimp only [lengthMem]
        rw [store64Mem_outside_stack hbound hstkBounds 48 (by decide) _ q hnq]
        exact hinv8.outside q hnq }

  refine ⟨m13, s13, hb13, hag13, hShaPre, fun mf f tailEvs htail => ?_⟩
  have w13 := SailWalk.step' (by rw [hs12_pc]; exact (hne 0x62 (by decide)).1) (by rw [hs12_pc]; exact (hne 0x62 (by decide)).2)
    hs13 rfl hs13_eq hag13 htail
  have w12 := SailWalk.step' (by rw [hs11_pc]; exact (hne 0x5e (by decide)).1) (by rw [hs11_pc]; exact (hne 0x5e (by decide)).2)
    hs12 rfl hs12_eq hag12 w13
  have w11 := SailWalk.step' (by rw [hsPtr_pc]; exact (hne 0x5c (by decide)).1) (by rw [hsPtr_pc]; exact (hne 0x5c (by decide)).2)
    hs11 rfl hs11_eq hag11 w12
  have wPtr := SailWalk.step'
    (by rw [hsLen_pc]; exact (hne 0x5a (by decide)).1)
    (by rw [hsLen_pc]; exact (hne 0x5a (by decide)).2) hStepPtr rfl rfl hagPtr w11
  have wLen := SailWalk.step'
    (by rw [hs10_pc]; exact (hne 0x58 (by decide)).1)
    (by rw [hs10_pc]; exact (hne 0x58 (by decide)).2) hStepLen rfl rfl hagLen wPtr
  have w10 := SailWalk.step' (by rw [hs9_pc]; exact (hne 0x54 (by decide)).1) (by rw [hs9_pc]; exact (hne 0x54 (by decide)).2)
    hs10 rfl hs10_eq hag10 wLen
  have w9 := SailWalk.step' (by rw [hs8_pc]; exact (hne 0x52 (by decide)).1) (by rw [hs8_pc]; exact (hne 0x52 (by decide)).2)
    hs9 rfl hs9_eq hag9 w10
  rw [hev9, hev10, hLenEv, hPtrEv, hev11, hev12, hev13] at w9
  have hwalk := hcopy mf f _ w9
  have hrng : (List.range' 0 8).flatMap (copyPairEvents e.layout.caller (e.cpu.reg 2#5 - 112#64)) =
      copyLoopEvents e.layout.caller (e.cpu.reg 2#5 - 112#64) := by
    simp [copyLoopEvents, List.range_eq_range']
  rw [hrng] at hwalk
  simpa only [shaSetupEvents, List.append_assoc, List.cons_append, List.nil_append] using hwalk

/-! ### SHA256 Callee Composition (`0xb0..`) & Epilogue (`0x60..0x64`) -/

abbrev mkShaEnv := shortEnv

private def shaArgs (a : Args) (sp1 : Addr) : Lantern.Reference.Sha256Short.Args :=
  { bytes := sp1.toNat
    length := (sp1 + 48#64).toNat
    digest := a.out }

private structure ShaExitState (e : SeedEnv)
    (m : Lantern.Reference.Memory) (a : Args) (s : CPU) : Prop where
  pc : s.pc = e.layout.caller + 0x66#64
  sp : s.reg 2#5 = e.cpu.reg 2#5 - 112#64
  a0 : s.reg 10#5 = 0#64
  pres : ∀ r ∈ lp64dPreservedRegs, s.reg (BitVec.ofNat 5 r) =
    if r = 2 then e.cpu.reg 2#5 - 112#64 else e.cpu.reg (BitVec.ofNat 5 r)
  loaded : CodeLoaded a.preset e.layout s.mem
  slotRa : read64Mem s.mem (e.cpu.reg 2#5 - 112#64 + 96#64) = e.cpu.reg 1#5
  result : ∃ seed, ethLibSeed m a = .ok seed ∧ HoldsBytes s.mem a.out ⟨seed.toArray⟩
  outside : ∀ q, ¬spec.writable m a q → ¬stack e q → s.mem q = m q

private theorem sha_msg_in_caller_stack {e : SeedEnv}
    (hbound : e.bound = stackBoundVal)
    (hstkBounds : 0x80000000 + stackBoundVal ≤ (e.cpu.reg 2#5).toNat ∧ (e.cpu.reg 2#5).toNat ≤ 0x100000000)
    {p : Address} (hp : Within (e.cpu.reg 2#5 - 112#64).toNat 44 p) :
    stack e p := by
  have ⟨_, hsp1_nat⟩ := stack_ge_bound hstkBounds
  unfold Within at hp; rw [hsp1_nat] at hp
  unfold stack; rw [hbound, show (2 : Reg) = 2#5 from rfl]
  unfold stackBoundVal at *; omega

private theorem sha_stack_in_caller_stack {e : SeedEnv}
    (hbound : e.bound = stackBoundVal)
    (hstkBounds : 0x80000000 + stackBoundVal ≤ (e.cpu.reg 2#5).toNat ∧ (e.cpu.reg 2#5).toNat ≤ 0x100000000)
    {s2 p : Address} (hs2 : s2 = e.cpu.reg 2#5 - 112#64)
    (hp : s2.toNat - 624 ≤ p.toNat ∧ p.toNat < s2.toNat) :
    stack e p := by
  have ⟨_, hsp1_nat⟩ := stack_ge_bound hstkBounds
  rw [hs2, hsp1_nat] at hp
  unfold stack; rw [hbound, show stackBoundVal = 736 from rfl, show (2 : Reg) = 2#5 from rfl]
  rw [show (736 : Nat) = 112 + 624 from rfl, ← Nat.sub_sub]
  exact ⟨hp.1, Nat.lt_of_lt_of_le hp.2 (Nat.sub_le _ _)⟩

private theorem sha_stackUse_to_caller
    (hstkBounds : 0x80000000 + stackBoundVal ≤ (e_sp0 : Addr).toNat ∧ e_sp0.toNat ≤ 0x100000000)
    {s2 ev_sp : Addr} (hs2 : s2 = e_sp0 - 112#64)
    (hsub : (s2 - ev_sp).toNat ≤ 624) :
    (e_sp0 - ev_sp).toNat ≤ stackBoundVal := by
  have ⟨_, hsp1_nat⟩ := stack_ge_bound hstkBounds
  have h624 : 624 ≤ s2.toNat := by
    rw [hs2, hsp1_nat]; unfold stackBoundVal at hstkBounds; omega
  have hbound_le : s2.toNat - 624 ≤ ev_sp.toNat ∧ ev_sp.toNat ≤ s2.toNat := by
    constructor <;> bv_omega
  rw [hs2, hsp1_nat] at hbound_le
  unfold stackBoundVal at hstkBounds ⊢; bv_omega

private theorem shaEnv_ready {e : SeedEnv}
    {m : Lantern.Reference.Memory} {a : Args} (hr : RunEnv e m a)
    {mPre : SailMachine} {sPre : CPU}
    (hbPre : ScalarBoard mPre) (hagPre : StateAgrees ramWindowPred mPre sPre)
    (hsp : ShaPreState e m a sPre) :
    let sp1 := e.cpu.reg 2#5 - 112#64
    let sa := shaArgs a sp1
    let eSha := mkShaEnv e mPre sPre
    Lantern.Reference.Sha256Short.spec.entry sPre.mem sa ∧
    Lantern.RISCV64.lantern_sha256_short.fixEnv eSha ∧
    Admissible (Lantern.Reference.Sha256Short.argsList sa)
      (Lantern.Reference.Sha256Short.spec.stackBound .riscv64 sPre.mem sa)
      (Lantern.Reference.Sha256Short.spec.readable sPre.mem sa)
      (Lantern.Reference.Sha256Short.spec.writable sPre.mem sa) eSha sPre.mem := by
  have ⟨hfix, hadm, hent⟩ := hr
  rcases hfix with ⟨hLayout, _, _, _, hPlacedEq, _, hcrEq, hcwEq, _⟩
  have hbase8 := hLayout.callerAligned
  have hcaller := hLayout.callerRAM
  have hplaced0 : RAMWindow e.base e.textBytes := hPlacedEq ▸ hadm.placed
  have hbound : e.bound = stackBoundVal := hadm.stackBound
  have hstkBounds : 0x80000000 + stackBoundVal ≤ (e.cpu.reg 2#5).toNat ∧ (e.cpu.reg 2#5).toNat ≤ 0x100000000 := by
    have h := hadm.stackRAM
    change 0x80000000 + stackBoundVal ≤ (e.cpu.reg 2).toNat ∧ (e.cpu.reg 2).toNat ≤ 0x100000000 at h
    simpa [show (2 : Reg) = 2#5 from rfl] using h
  let sp0 := e.cpu.reg 2#5
  let sp1 := sp0 - 112#64
  have ⟨_, hsp1_nat⟩ := stack_ge_bound hstkBounds
  have hShaPlaced := hLayout.shortRAM
  have hShaLoaded : Lantern.RISCV64.lantern_sha256_short.CodeLoaded
      e.layout.short e.layout.shortSpan sPre.mem := hsp.loaded.short
  have hShaFix := hLayout.shortFix mPre sPre
  have hstkMsg_sub : ∀ p, Within sp1.toNat 44 p → stack e p := fun _ hp =>
    sha_msg_in_caller_stack hbound hstkBounds hp
  have hstkSha_sub : ∀ p, stack (mkShaEnv e mPre sPre) p → stack e p := fun _ hp =>
    sha_stack_in_caller_stack hbound hstkBounds hsp.sp hp
  have hImgSub : ∀ p, image (mkShaEnv e mPre sPre) p → image e p :=
    fun _ hp => hLayout.shortWithin hp
  have ⟨_, _, _, _, _, _, hOutAl, hOutFits, _⟩ := hent
  have hfit_sp1 : Fits sp1.toNat 44 := by
    unfold Fits; dsimp only [sp1, sp0]; rw [hsp1_nat]; unfold stackBoundVal at hstkBounds; omega
  have hLenNat : (sp1 + 48#64).toNat = sp0.toNat - 112 + 48 :=
    stack_add_toNat hstkBounds 48 (by decide)
  have hLenFit : Fits (sp1 + 48#64).toNat 8 := by
    have hh := hstkBounds.2
    change sp0.toNat ≤ 0x100000000 at hh
    unfold Fits
    rw [hLenNat]
    omega
  have hLenFrame : ∀ p, Within (sp1 + 48#64).toNat 8 p → stack e p := by
    intro p hp
    unfold Within at hp
    rw [hLenNat] at hp
    unfold stack
    rw [hbound]
    change sp0.toNat - stackBoundVal ≤ p.toNat ∧ p.toNat < sp0.toNat
    have hle : 112 ≤ sp0.toNat := (stack_ge_bound hstkBounds).1
    unfold stackBoundVal
    omega
  have hCount : (shaArgs a sp1).byteCount sPre.mem = 44 := hsp.count
  have hShaEnt : Lantern.Reference.Sha256Short.spec.entry sPre.mem (shaArgs a sp1) := by
    change sp1.toNat < 2 ^ 64 ∧ (shaArgs a sp1).byteCount sPre.mem ≤ 96 ∧
      Fits sp1.toNat ((shaArgs a sp1).byteCount sPre.mem) ∧ a.out % 8 = 0 ∧ Fits a.out 32 ∧
      Apart sp1.toNat ((shaArgs a sp1).byteCount sPre.mem) a.out 32 ∧
      (sp1 + 48#64).toNat % 8 = 0 ∧ Fits (sp1 + 48#64).toNat 8 ∧
      Apart (sp1 + 48#64).toNat 8 a.out 32
    rw [hCount]
    refine ⟨sp1.isLt, by decide, hfit_sp1, hOutAl, hOutFits, ?_, ?_, hLenFit, ?_⟩
    · exact within_apart_of_disjoint (by decide) (by decide) hfit_sp1 hOutFits
        (fun q hq hw => (hadm.stackApart q (hstkMsg_sub q hq)).2.2 hw)
    · exact stack_align8_of_sub hstkBounds hadm.spAligned 48 (by decide) (by decide)
    · exact within_apart_of_disjoint (by decide) (by decide) hLenFit hOutFits
        (fun q hq hw => (hadm.stackApart q (hLenFrame q hq)).2.2 hw)
  have hReadShape : ∀ p, Lantern.Reference.Sha256Short.spec.readable sPre.mem (shaArgs a sp1) p →
      Within sp1.toNat 44 p ∨ Within (sp1 + 48#64).toNat 8 p := by
    intro p hp
    change Within sp1.toNat ((shaArgs a sp1).byteCount sPre.mem) p ∨
      Within (sp1 + 48#64).toNat 8 p at hp
    rwa [hCount] at hp
  have hShaAdm : Admissible (Lantern.Reference.Sha256Short.argsList (shaArgs a sp1))
      (Lantern.Reference.Sha256Short.spec.stackBound .riscv64 sPre.mem (shaArgs a sp1))
      (Lantern.Reference.Sha256Short.spec.readable sPre.mem (shaArgs a sp1))
      (Lantern.Reference.Sha256Short.spec.writable sPre.mem (shaArgs a sp1))
      (mkShaEnv e mPre sPre) sPre.mem := by
    refine
      { board := hbPre
        view := hagPre
        placed := hShaPlaced
        imageRead := hShaLoaded
        memory := fun _ => rfl
        pc := by change sPre.pc = (e.layout.short) + 0#64; rw [BitVec.add_zero]; exact hsp.pc
        argCount := by simp [Lantern.Reference.Sha256Short.argsList]
        argRegs := fun i hi => by
          have hi3 : i < 3 := hi
          rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
          · change sPre.reg 10#5 = BitVec.ofNat 64 sp1.toNat
            rw [hsp.a0]; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt sp1.isLt]
          · change sPre.reg 11#5 = BitVec.ofNat 64 (sp1 + 48#64).toNat
            rw [hsp.a1, BitVec.ofNat_toNat, BitVec.setWidth_eq]
          · change sPre.reg 12#5 = BitVec.ofNat 64 a.out
            rw [hsp.a2]
        argFit := fun x hx => by
          simp only [Lantern.Reference.Sha256Short.argsList, shaArgs, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl
          · exact sp1.isLt
          · exact (sp1 + 48#64).isLt
          · have hfo := hOutFits; unfold Fits at hfo; omega
        spAligned := by
          have hspAl : (e.cpu.reg 2#5).toNat % 16 = 0 := hadm.spAligned
          change (sPre.reg 2#5).toNat % 16 = 0
          rw [hsp.sp, hsp1_nat]; unfold stackBoundVal at hstkBounds; omega
        stackBound := rfl
        stackRAM := by
          change 0x80000000 + 624 ≤ (sPre.reg 2#5).toNat ∧ (sPre.reg 2#5).toNat ≤ 0x100000000
          rw [hsp.sp, hsp1_nat]; unfold stackBoundVal at hstkBounds; omega
        raEven := by
          change (sPre.reg 1#5).toNat % 2 = 0
          rw [hsp.ra]; exact pc_mod2_at hcaller hbase8 (by decide) (by decide)
        stackApart := fun q hst_q => by
          have hst_e := hstkSha_sub q hst_q
          refine ⟨fun him => (hadm.stackApart q hst_e).1 (hImgSub q him), ?_, ?_⟩
          · intro hmsg_q
            have hBelow : q.toNat < sp1.toNat := by
              have hb := hst_q.2
              change q.toNat < (sPre.reg 2#5).toNat at hb
              rwa [hsp.sp] at hb
            rcases hReadShape q hmsg_q with hmsg | hlen
            · exact (Nat.not_lt_of_ge hmsg.1) hBelow
            · have hLenLower := hlen.1
              rw [hLenNat] at hLenLower
              rw [hsp1_nat] at hBelow
              dsimp only [sp0] at hLenLower
              omega
          · exact (hadm.stackApart q hst_e).2.2
        dataApart := fun q hwr_q him_q => hadm.dataApart q hwr_q (hImgSub q him_q)
        stackPerm := fun q hst_q => by
          have hp := hadm.stackPerm q (hstkSha_sub q hst_q)
          exact ⟨by change ramWindowPred q 1 = true; rw [← hcrEq]; exact hp.1,
                 by change ramWindowPred q 1 = true; rw [← hcwEq]; exact hp.2⟩
        readPerm := fun q hmsg_q => by
          change ramWindowPred q 1 = true
          rw [← hcrEq]
          rcases hReadShape q hmsg_q with hmsg | hlen
          · exact (hadm.stackPerm q (hstkMsg_sub q hmsg)).1
          · exact (hadm.stackPerm q (hLenFrame q hlen)).1
        writePerm := fun q hwr_q => by
          have hp := hadm.writePerm q hwr_q
          exact ⟨by change ramWindowPred q 1 = true; rw [← hcrEq]; exact hp.1,
                 by change ramWindowPred q 1 = true; rw [← hcwEq]; exact hp.2⟩ }
  exact ⟨hShaEnt, hShaFix, hShaAdm⟩

private theorem sha_step {e : SeedEnv}
    {m : Lantern.Reference.Memory} {a : Args} (hr : RunEnv e m a)
    {mPre : SailMachine} {sPre : CPU}
    (hbPre : ScalarBoard mPre) (hagPre : StateAgrees ramWindowPred mPre sPre)
    (hsp : ShaPreState e m a sPre)
    (hnoOv : u64At m a.epoch + epochsPerHistoricalVector a.preset < 2 ^ 64) :
    ∃ mSha sSha evsSha,
      ScalarBoard mSha ∧ StateAgrees ramWindowPred mSha sSha ∧
      Lantern.RISCV64.lantern_sha256_short.SailWalk e.layout.shortSpan e.layout.short e.layout.crypto
        mPre sPre mSha sSha evsSha ∧
      ShaExitState e m a sSha ∧
      (∀ w, dataBytes e w evsSha =
        (dataBytes (mkShaEnv e mPre sPre) w evsSha).filter (fun p => !decide (stack e p) && !decide (image e p))) ∧
      calls e evsSha = calls (mkShaEnv e mPre sPre) evsSha ∧
      stackUse e evsSha ≤ stackBoundVal ∧
      evsSha.length ≤ 18 + 6 * 44 + 2 * (Crypto.RISCV64.callCode 44).length := by
  have ⟨hfix, hadm, hent⟩ := hr
  have hfix' := hfix
  rcases hfix with ⟨hLayout, _, _, _, hPlacedEq, _, _, _, _⟩
  have hplaced0 : RAMWindow e.base e.textBytes := hPlacedEq ▸ hadm.placed
  have hbound : e.bound = stackBoundVal := hadm.stackBound
  have hstkBounds : 0x80000000 + stackBoundVal ≤ (e.cpu.reg 2#5).toNat ∧ (e.cpu.reg 2#5).toNat ≤ 0x100000000 := by
    have h := hadm.stackRAM
    change 0x80000000 + stackBoundVal ≤ (e.cpu.reg 2).toNat ∧ (e.cpu.reg 2).toNat ≤ 0x100000000 at h
    simpa [show (2 : Reg) = 2#5 from rfl] using h
  let sp0 := e.cpu.reg 2#5
  let sp1 := sp0 - 112#64
  have ⟨_, hsp1_nat⟩ := stack_ge_bound hstkBounds
  obtain ⟨hShaEnt, hShaFix, hShaAdm⟩ := shaEnv_ready hr hbPre hagPre hsp
  let shaEnv := mkShaEnv e mPre sPre
  let shaA := shaArgs a sp1
  have hChildAdm : Lantern.RISCV64.lantern_sha256_short.machine.admissible shaEnv sPre.mem shaA :=
    ⟨hShaFix, hShaAdm⟩
  obtain ⟨⟨fSha, rSha, hShaExec⟩, hEq⟩ :=
    Lantern.RISCV64.lantern_sha256_short.equal shaEnv sPre.mem shaA hShaEnt hChildAdm
  have hbSha := Lantern.RISCV64.lantern_sha256_short.exec_full_board hShaEnt hChildAdm hShaExec
  obtain ⟨hGuarSha, hRetSha⟩ := hEq fSha rSha hShaExec
  rcases hShaExec with ⟨evsSha, hw, rfl⟩
  let mSha := fSha.sail
  let sSha := fSha.cpu
  have hWalkSha : Lantern.RISCV64.lantern_sha256_short.SailWalk
      e.layout.shortSpan e.layout.short e.layout.crypto mPre sPre mSha sSha evsSha := hw
  have hagSha : StateAgrees ramWindowPred mSha sSha := sailWalk_sha_stateAgrees hWalkSha
  have hstkSha_sub : ∀ p, stack (mkShaEnv e mPre sPre) p → stack e p := fun _ hp =>
    sha_stack_in_caller_stack hbound hstkBounds hsp.sp hp
  have hmem_pres : ∀ q, ¬spec.writable m a q → ¬stack e q → sSha.mem q = sPre.mem q := fun q hnw hns =>
    hGuarSha.unchanged q hnw (fun h => h) (fun hst_q => hns (hstkSha_sub q hst_q))
  have hpcSha : sSha.pc = e.layout.caller + 0x66#64 := by
    have h0 := hRetSha.1; change sSha.pc = sPre.reg 1#5 at h0; rw [h0, hsp.ra]
  have hspSha : sSha.reg 2#5 = sp1 := by
    have h2 := hRetSha.2 2 (by decide); change sSha.reg 2#5 = sPre.reg 2#5 at h2; rw [h2, hsp.sp]
  have ha0Sha : sSha.reg 10#5 = 0#64 := by
    have hst : (sSha.reg 10#5).toNat = 0 := hGuarSha.result.1
    exact BitVec.eq_of_toNat_eq hst
  have hloadSha : CodeLoaded a.preset e.layout sSha.mem :=
    LoadedSeed.of_image_eq hLayout hsp.loaded fun q hq =>
      hmem_pres q (fun hw => hadm.dataApart q hw hq) (fun hs => (hadm.stackApart q hs).1 hq)
  have hslotRaSha : read64Mem sSha.mem (sp1 + 96#64) = e.cpu.reg 1#5 := by
    rw [← hsp.slotRa]
    apply read64Mem_congr_bytes; intro j hj
    have hst : stack e (sp1 + 96#64 + BitVec.ofNat 64 j) := by
      unfold stack; rw [hbound, show (2 : Reg) = 2#5 from rfl]
      have ha := stack_add_toNat hstkBounds (96 + j) (by omega)
      rw [← bv_ofNat_add 96 j, ← BitVec.add_assoc, show BitVec.ofNat 64 96 = 96#64 from rfl] at ha
      rw [ha]; unfold stackBoundVal at hstkBounds ⊢; omega
    have hns_sha : ¬stack (mkShaEnv e mPre sPre) (sp1 + 96#64 + BitVec.ofNat 64 j) := by
      intro hs_sha; unfold stack at hs_sha
      change (sPre.reg 2#5).toNat - 624 ≤ (sp1 + 96#64 + BitVec.ofNat 64 j).toNat ∧
        (sp1 + 96#64 + BitVec.ofNat 64 j).toNat < (sPre.reg 2#5).toNat at hs_sha
      have ha := stack_add_toNat hstkBounds (96 + j) (by omega)
      rw [← bv_ofNat_add 96 j, ← BitVec.add_assoc, show BitVec.ofNat 64 96 = 96#64 from rfl] at ha
      rw [hsp.sp, ha, hsp1_nat] at hs_sha; omega
    have hnw : ¬spec.writable m a (sp1 + 96#64 + BitVec.ofNat 64 j) :=
      (hadm.stackApart _ hst).2.2
    exact hGuarSha.unchanged _ hnw (fun h => h) hns_sha
  have hseedRes : ∃ seed, ethLibSeed m a = .ok seed ∧ HoldsBytes sSha.mem a.out ⟨seed.toArray⟩ :=
    holdsBytes_of_sha256Short m sPre.mem sSha.mem a sp1.toNat (sp1 + 48#64).toNat
      hsp.count hnoOv hsp.msg hGuarSha.result.2
  have heSha_img : ∀ p, image (mkShaEnv e mPre sPre) p → image e p :=
    fun _ hp => hLayout.shortWithin hp
  have hExit : ShaExitState e m a sSha :=
    { pc := hpcSha
      sp := hspSha
      a0 := ha0Sha
      pres := fun r hr_mem => by
        have h1 := hRetSha.2 r hr_mem
        change sSha.reg (BitVec.ofNat 5 r) = sPre.reg (BitVec.ofNat 5 r) at h1
        rw [h1, hsp.pres r hr_mem]
      loaded := hloadSha
      slotRa := hslotRaSha
      result := hseedRes
      outside := fun q hnw hns => by rw [hmem_pres q hnw hns]; exact hsp.outside q hns }
  have hdataSha : ∀ w, dataBytes e w evsSha =
      (dataBytes (mkShaEnv e mPre sPre) w evsSha).filter (fun p => !decide (stack e p) && !decide (image e p)) :=
    fun w => dataBytes_filter_subset e (mkShaEnv e mPre sPre) w evsSha hstkSha_sub heSha_img
  have hcallsSha : calls e evsSha = calls (mkShaEnv e mPre sPre) evsSha :=
    calls_target_of_sha hfix' hShaFix (hLayout.cryptoAddress mPre sPre) hGuarSha.calls
  have hstkUseSha : stackUse e evsSha ≤ stackBoundVal := by
    apply stackUse_le_of_all
    intro ev hev
    have hgu : stackUse (mkShaEnv e mPre sPre) evsSha ≤ 624 := hGuarSha.stack
    have hsp_ev : (sPre.reg 2#5 - ev.sp).toNat ≤ 624 := by
      unfold stackUse at hgu
      have hmem : ((mkShaEnv e mPre sPre).cpu.reg 2 - ev.sp).toNat ∈
          (evsSha.map fun ev => ((mkShaEnv e mPre sPre).cpu.reg 2 - ev.sp).toNat) :=
        List.mem_map.mpr ⟨ev, hev, rfl⟩
      exact Nat.le_trans (mem_le_foldl_max hmem) hgu
    rw [show (2 : Reg) = 2#5 from rfl]
    exact sha_stackUse_to_caller hstkBounds hsp.sp hsp_ev
  have hsteps : evsSha.length ≤ Lantern.RISCV64.lantern_sha256_short.stepBound sPre.mem shaA :=
    hGuarSha.steps
  have hCount : shaA.byteCount sPre.mem = 44 := hsp.count
  rw [Lantern.RISCV64.lantern_sha256_short.stepBound, hCount] at hsteps
  exact ⟨mSha, sSha, evsSha, hbSha, hagSha, hWalkSha, hExit, hdataSha, hcallsSha, hstkUseSha, hsteps⟩

def epilogueEvents (base sp0 : Addr) : List Event :=
  let sp1 := sp0 - 112#64
  [ { pc := base + 0x66#64, sp := sp1, accesses := [⟨false, sp1 + 96#64, 8⟩], target := none }
  , { pc := base + 0x68#64, sp := sp1, accesses := [], target := none }
  , { pc := base + 0x6a#64, sp := sp0, accesses := [], target := none } ]

private theorem eval_epilogue {e : SeedEnv}
    {m : Lantern.Reference.Memory} {a : Args} (hr : RunEnv e m a)
    {mSha : SailMachine} {sSha : CPU}
    (hbSha : ScalarBoard mSha) (hagSha : StateAgrees ramWindowPred mSha sSha)
    (hsh : ShaExitState e m a sSha) :
    ∃ mf f,
      ScalarBoard mf ∧ StateAgrees ramWindowPred mf f ∧
      SailWalk e.layout mSha sSha mf f
        (epilogueEvents e.layout.caller (e.cpu.reg 2#5)) ∧
      f.pc = e.cpu.reg 1#5 ∧
      f.reg 10#5 = 0#64 ∧
      (∀ r ∈ lp64dPreservedRegs, f.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      (∃ seed, ethLibSeed m a = .ok seed ∧ HoldsBytes f.mem a.out ⟨seed.toArray⟩) ∧
      (∀ q, ¬spec.writable m a q → ¬stack e q → f.mem q = m q) := by
  have ⟨hfix, hadm, _⟩ := hr
  rcases hfix with ⟨hLayout, _, _, _, hPlacedEq, _, _, _, _⟩
  have hbase8 := hLayout.callerAligned
  have hcaller := hLayout.callerRAM
  have hplaced0 : RAMWindow e.base e.textBytes := hPlacedEq ▸ hadm.placed
  have hstkBounds : 0x80000000 + stackBoundVal ≤ (e.cpu.reg 2#5).toNat ∧ (e.cpu.reg 2#5).toNat ≤ 0x100000000 := by
    have h := hadm.stackRAM
    change 0x80000000 + stackBoundVal ≤ (e.cpu.reg 2).toNat ∧ (e.cpu.reg 2).toNat ≤ 0x100000000 at h
    simpa [show (2 : Reg) = 2#5 from rfl] using h
  have hspAl : (e.cpu.reg 2#5).toNat % 16 = 0 := hadm.spAligned
  let sp0 := e.cpu.reg 2#5
  let sp1 := sp0 - 112#64
  have hne : ∀ off < codeSize, e.layout.caller + BitVec.ofNat 64 off ≠ e.layout.mix ∧
      e.layout.caller + BitVec.ofNat 64 off ≠ e.layout.short := fun _ hoff => hLayout.outsideCallees hoff

  -- 0x66: i_60 (c.ldsp ra, 96(sp))
  have hhw60 : expectedHalfAt e.layout a.preset 0x66 = 0x7086#16 := by
    rw [staticHalf e.layout a.preset 0x66 (by decide) (by decide) (by decide)]
    cases a.preset <;> decide
  have hs_win96 : RAMWindow (sSha.reg 2#5 + (12#6 +++ 0#3).zeroExtend 64) 8 := by
    rw [hsh.sp, show (12#6 +++ 0#3 : BitVec 9).zeroExtend 64 = 96#64 from by decide]
    exact stack_win_of_sub hstkBounds 96 8 (by omega)
  have hs_al96 : (sSha.reg 2#5 + (12#6 +++ 0#3).zeroExtend 64).toNat % 8 = 0 := by
    rw [hsh.sp, show (12#6 +++ 0#3 : BitVec 9).zeroExtend 64 = 96#64 from by decide]
    exact stack_align8_of_sub hstkBounds hspAl 96 (by omega) (by decide)
  obtain ⟨m1, hs1, hb1, hag1⟩ := step_rvc_ldsp hbSha hagSha hcaller hbase8 hsh.loaded 0x66 hsh.pc (by decide) (by decide)
    0x7086#16 hhw60 (by decide) 12#6 1#5 (dec16_part2 mSha hbSha.misa).2.2.1 hs_win96 hs_al96
  obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = cpuStep sSha i_60 := ⟨_, rfl⟩
  rw [← hs1_eq] at hag1
  have hs1_pc : s1.pc = e.layout.caller + 0x68#64 := by rw [hs1_eq, cpuStep, cpuPut_pc]; simp [cpuAdvance, hsh.pc, BitVec.add_assoc]
  have hs1_mem : s1.mem = sSha.mem := by rw [hs1_eq, cpuStep, cpuPut_mem, cpuAdvance_mem]
  have hs1_load : CodeLoaded a.preset e.layout s1.mem := by rw [hs1_mem]; exact hsh.loaded
  have hs1_ra : s1.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs1_eq, cpuStep, cpuPut_reg_eq _ (by decide), hsh.sp,
      show (12#6 +++ 0#3 : BitVec 9).zeroExtend 64 = 96#64 from by decide, hsh.slotRa]
  have hs1_reg {r : Reg} (hr1 : r ≠ 1#5) : s1.reg r = sSha.reg r := by
    rw [hs1_eq, cpuStep, cpuPut_reg_ne _ 1#5 r hr1]; rfl
  have hs1_sp : s1.reg 2#5 = sp1 := (hs1_reg (by decide)).trans hsh.sp
  have hev1 : mkEvent sSha i_60 = { pc := e.layout.caller + 0x66#64, sp := sp1, accesses := [⟨false, sp1 + 96#64, 8⟩], target := none } := by
    simp [mkEvent, instrAccesses, hsh.pc, hsh.sp, sp1, sp0]

  -- 0x68: i_62 (c.addi16sp 112)
  have hhw62 : expectedHalfAt e.layout a.preset 0x68 = 0x6165#16 := by
    rw [staticHalf e.layout a.preset 0x68 (by decide) (by decide) (by decide)]
    cases a.preset <;> decide
  have hexp62 : (executeSupported i_62).run (setNextPC m1 (cpuAdvance s1 2).pc) =
      .ok (.ExecuteAs (.Make_instruction_I (.ITYPE ((7#6 +++ 0#4 : BitVec 10).signExtend 12, .Regidx 2#5, .Regidx 2#5, .ADDI))))
        (setNextPC m1 (cpuAdvance s1 2).pc) := by
    dsimp [i_62, executeSupported, executeScalar, sp]; rfl
  have hexec62 : (executeSupported (.Make_instruction_I (.ITYPE ((7#6 +++ 0#4 : BitVec 10).signExtend 12, .Regidx 2#5, .Regidx 2#5, .ADDI)))).run
        (setNextPC m1 (cpuAdvance s1 2).pc) =
      .ok (.Retire_Success ())
        (writeGpr (setNextPC m1 (cpuAdvance s1 2).pc) 2#5 (s1.reg 2#5 + (7#6 +++ 0#4 : BitVec 10).signExtend 64)) := by
    have he := exec_ITYPE (setNextPC m1 (cpuAdvance s1 2).pc) s1 (hag1.regs.next _) ((7#6 +++ 0#4 : BitVec 10).signExtend 12) 2#5 2#5 .ADDI
    simpa only [show ((7#6 +++ 0#4 : BitVec 10).signExtend 12).signExtend 64 = (7#6 +++ 0#4 : BitVec 10).signExtend 64 from by decide] using he
  obtain ⟨m2, hs2, hb2, hag2⟩ := step_rvc_gpr hb1 hag1 hcaller hbase8 hs1_load 0x68 hs1_pc (by decide) (by decide)
    0x6165#16 hhw62 (by decide) i_62 (dec16_part2 m1 hb1.misa).2.2.2.1 _ 2#5 _ hexp62 hexec62 rfl
  obtain ⟨s2, hs2_eq⟩ : ∃ s2, s2 = cpuStep s1 i_62 := ⟨_, rfl⟩
  rw [← hs2_eq] at hag2
  have hs2_pc : s2.pc = e.layout.caller + 0x6a#64 := by rw [hs2_eq, cpuStep, cpuPut_pc]; simp [cpuAdvance, hs1_pc, BitVec.add_assoc]
  have hs2_mem : s2.mem = sSha.mem := by rw [hs2_eq, cpuStep, cpuPut_mem, cpuAdvance_mem, hs1_mem]
  have hs2_load : CodeLoaded a.preset e.layout s2.mem := by rw [hs2_mem]; exact hsh.loaded
  have hs2_sp : s2.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs2_eq, cpuStep, cpuPut_reg_eq _ (by decide), hs1_sp,
      show (7#6 +++ 0#4 : BitVec 10).signExtend 64 = 112#64 from by decide]
    exact BitVec.sub_add_cancel sp0 112#64
  have hs2_reg {r : Reg} (hr2 : r ≠ 2#5) : s2.reg r = s1.reg r := by
    rw [hs2_eq, cpuStep, cpuPut_reg_ne _ 2#5 r hr2]; rfl
  have hev2 : mkEvent s1 i_62 = { pc := e.layout.caller + 0x68#64, sp := sp1, accesses := [], target := none } := by
    simp [mkEvent, instrAccesses, hs1_pc, hs1_sp]

  -- 0x6a: i_64 (c.jr ra)
  have hhw64 : expectedHalfAt e.layout a.preset 0x6a = 0x8082#16 := by
    rw [staticHalf e.layout a.preset 0x6a (by decide) (by decide) (by decide)]
    cases a.preset <;> decide
  have hra_even : (s2.reg 1#5).toNat % 2 = 0 := by
    rw [hs2_reg (by decide), hs1_ra]
    exact hadm.raEven
  obtain ⟨mf, hsf, hbf, hagf⟩ := step_i_64 hb2 hag2 hcaller hbase8 hs2_load 0x6a hs2_pc (by decide) (by decide)
    hhw64 hra_even
  obtain ⟨f, hf_eq⟩ : ∃ f, f = cpuStep s2 i_64 := ⟨_, rfl⟩
  rw [← hf_eq] at hagf
  have hev3 : mkEvent s2 i_64 = { pc := e.layout.caller + 0x6a#64, sp := e.cpu.reg 2#5, accesses := [], target := none } := by
    simp [mkEvent, instrAccesses, hs2_pc, hs2_sp]
  have hf_pc : f.pc = e.cpu.reg 1#5 := by
    rw [hf_eq, cpuStep, hs2_reg (by decide), hs1_ra]
  have hf_a0 : f.reg 10#5 = 0#64 := by
    rw [hf_eq, cpuStep]
    exact (hs2_reg (by decide)).trans ((hs1_reg (by decide)).trans hsh.a0)
  have hf_pres : ∀ r ∈ lp64dPreservedRegs, f.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr_mem
    by_cases hr2 : r = 2
    · subst hr2; rw [hf_eq, cpuStep]; change s2.reg 2#5 = e.cpu.reg 2#5; exact hs2_sp
    · have hne_r := lp64d_preserved_ne hr_mem hr2
      rw [hf_eq, cpuStep]
      exact (hs2_reg hne_r.2.2.1).trans ((hs1_reg hne_r.2.1).trans (by simpa [hr2] using hsh.pres r hr_mem))
  have hf_mem : f.mem = sSha.mem := by rw [hf_eq, cpuStep, hs2_mem]
  have w3 := SailWalk.last' (layout := e.layout) (by rw [hs2_pc]; exact (hne 0x6a (by decide)).1) (by rw [hs2_pc]; exact (hne 0x6a (by decide)).2)
    hsf rfl hf_eq hagf
  have w2 := SailWalk.step' (by rw [hs1_pc]; exact (hne 0x68 (by decide)).1) (by rw [hs1_pc]; exact (hne 0x68 (by decide)).2)
    hs2 rfl hs2_eq hag2 w3
  have w1 := SailWalk.step' (by rw [hsh.pc]; exact (hne 0x66 (by decide)).1) (by rw [hsh.pc]; exact (hne 0x66 (by decide)).2)
    hs1 rfl hs1_eq hag1 w2
  rw [hev1, hev2, hev3] at w1
  refine ⟨mf, f, hbf, hagf, ?_, hf_pc, hf_a0, hf_pres, ?_, ?_⟩
  · simpa only [epilogueEvents, sp1, sp0] using w1
  · rw [hf_mem]; exact hsh.result
  · intro q hnw hns; rw [hf_mem]; exact hsh.outside q hnw hns

/-! ### Complete Execution Result & Decomposition -/

private structure NormalResult (e : SeedEnv)
    (m : Lantern.Reference.Memory) (a : Args) where
  mPreMix : SailMachine
  sPreMix : CPU
  hbPreMix : ScalarBoard mPreMix
  hagPreMix : StateAgrees ramWindowPred mPreMix sPreMix
  hpm : PreMixState e m a sPreMix
  mMix : SailMachine
  sMix : CPU
  evsMix : List Event
  hMixWalk : Lantern.RISCV64.lantern_get_randao_mix.SailWalk ramWindowPred mPreMix sPreMix mMix sMix evsMix
  hdataMix : ∀ w, dataBytes e w evsMix =
    (dataBytes (mkMixEnv e a.preset mPreMix sPreMix) w evsMix).filter (fun p => !decide (stack e p) && !decide (image e p))
  hcallsMix : calls e evsMix = []
  hstkMix : stackUse e evsMix ≤ stackBoundVal
  hstepsMix : evsMix.length ≤ (match a.preset with | .mainnet => 19 | .minimal => 18)
  mPreSha : SailMachine
  sPreSha : CPU
  hbPreSha : ScalarBoard mPreSha
  hagPreSha : StateAgrees ramWindowPred mPreSha sPreSha
  hsp : ShaPreState e m a sPreSha
  mSha : SailMachine
  sSha : CPU
  evsSha : List Event
  hShaWalk : Lantern.RISCV64.lantern_sha256_short.SailWalk e.layout.shortSpan e.layout.short e.layout.crypto
    mPreSha sPreSha mSha sSha evsSha
  hdataSha : ∀ w, dataBytes e w evsSha =
    (dataBytes (mkShaEnv e mPreSha sPreSha) w evsSha).filter (fun p => !decide (stack e p) && !decide (image e p))
  hcallsSha : calls e evsSha = calls (mkShaEnv e mPreSha sPreSha) evsSha
  hstkSha : stackUse e evsSha ≤ stackBoundVal
  hstepsSha : evsSha.length ≤ 18 + 6 * 44 + 2 * (Crypto.RISCV64.callCode 44).length
  mf : SailMachine
  f : CPU
  evs : List Event
  hevs : evs =
    prefixEvents a.preset e.layout.caller (e.cpu.reg 2#5) (addr a.epoch) ++
    preMixEvents e.layout (e.cpu.reg 2#5) (addr a.domain_type) ++
    evsMix ++
    copyLoopEvents e.layout.caller (e.cpu.reg 2#5 - 112#64) ++
    shaSetupEvents e.layout (e.cpu.reg 2#5 - 112#64) ++
    evsSha ++
    epilogueEvents e.layout.caller (e.cpu.reg 2#5)
  board : ScalarBoard mf
  agrees : StateAgrees ramWindowPred mf f
  hwalk : SailWalk e.layout e.sail e.cpu mf f evs
  hpc : f.pc = e.cpu.reg 1#5
  ha0 : f.reg 10#5 = 0#64
  hpres : ∀ r ∈ lp64dPreservedRegs, f.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)
  hres : ∃ seed, ethLibSeed m a = .ok seed ∧ HoldsBytes f.mem a.out ⟨seed.toArray⟩
  hout : ∀ q, ¬spec.writable m a q → ¬stack e q → f.mem q = m q

private theorem eval_noOv {e : SeedEnv}
    {m : Lantern.Reference.Memory} {a : Args} (hr : RunEnv e m a)
    {mp : SailMachine} {sp_p : CPU}
    (hb : ScalarBoard mp) (hag : StateAgrees ramWindowPred mp sp_p) (hpfx : PrefixPost e m a sp_p)
    (hpfxWalk : ∀ mf f tailEvs,
      SailWalk e.layout mp sp_p mf f tailEvs →
      SailWalk e.layout e.sail e.cpu mf f
        (prefixEvents a.preset e.layout.caller (e.cpu.reg 2#5) (addr a.epoch) ++ tailEvs))
    (hnoOv : u64At m a.epoch + epochsPerHistoricalVector a.preset < 2 ^ 64) :
    Nonempty (NormalResult e m a) := by
  obtain ⟨m11, s11, hb11, hag11, hpm, hpreMix⟩ := eval_pre_mix hr hb hag hpfx hnoOv
  obtain ⟨mMix, sMix, evsMix, hbMix, hagMix, hWalkMix, hmixExit, hdataMix, hcallsMix, hstkMix, hstepsMix⟩ :=
    mix_step hr hb11 hag11 hpm hnoOv
  obtain ⟨mPreSha, sPreSha, hbPreSha, hagPreSha, hsp, hcopySha⟩ :=
    eval_copy_and_sha_setup hr hbMix hagMix hmixExit
  obtain ⟨mSha, sSha, evsSha, hbSha, hagSha, hWalkSha, hshaExit, hdataSha, hcallsSha, hstkSha, hstepsSha⟩ :=
    sha_step hr hbPreSha hagPreSha hsp hnoOv
  obtain ⟨mf, f, hbf, hagf, hepi, hf_pc, hf_a0, hf_pres, hf_res, hf_out⟩ :=
    eval_epilogue hr hbSha hagSha hshaExit
  have hAfterSha : SailWalk e.layout mPreSha sPreSha mf f
      (evsSha ++ epilogueEvents e.layout.caller (e.cpu.reg 2#5)) :=
    SailWalk.callSha hsp.pc hWalkSha hepi
  have hAfterMix : SailWalk e.layout mMix sMix mf f
      ((copyLoopEvents e.layout.caller (e.cpu.reg 2#5 - 112#64) ++ shaSetupEvents e.layout (e.cpu.reg 2#5 - 112#64)) ++
        (evsSha ++ epilogueEvents e.layout.caller (e.cpu.reg 2#5))) :=
    hcopySha mf f _ hAfterSha
  have hAfterPreMix : SailWalk e.layout m11 s11 mf f
      (evsMix ++
        ((copyLoopEvents e.layout.caller (e.cpu.reg 2#5 - 112#64) ++ shaSetupEvents e.layout (e.cpu.reg 2#5 - 112#64)) ++
          (evsSha ++ epilogueEvents e.layout.caller (e.cpu.reg 2#5)))) :=
    SailWalk.callMix hpm.pc hWalkMix hAfterMix
  have hFull := hpfxWalk mf f _ (hpreMix mf f _ hAfterPreMix)
  refine ⟨⟨m11, s11, hb11, hag11, hpm, mMix, sMix, evsMix, hWalkMix, hdataMix, hcallsMix, hstkMix, hstepsMix,
    mPreSha, sPreSha, hbPreSha, hagPreSha, hsp, mSha, sSha, evsSha, hWalkSha, hdataSha, hcallsSha, hstkSha, hstepsSha,
    mf, f, _, rfl, hbf, hagf, ?_, hf_pc, hf_a0, hf_pres, hf_res, hf_out⟩⟩
  simpa only [List.append_assoc] using hFull

/-! ## Section 7: Contract Proofs (`stepBound`, `equal`, `publicTrace`, `nonVacuity`) -/

def stepBound (_ : Lantern.Reference.Memory) (a : Args) : Nat :=
  (match a.preset with | .mainnet => 63 | .minimal => 62) +
    (18 + 6 * 44 + 2 * (Crypto.RISCV64.callCode 44).length)

private theorem byteAt_eq_readLE_shift (m : Lantern.Reference.Memory) (a : Nat) :
    ∀ (w i : Nat), i < w → UInt8.ofNat (readLE m a w >>> (8 * i)) = byteAt m (a + i)
  | 0, _, hi => by omega
  | w + 1, 0, _ => by
    simp only [Nat.mul_zero, Nat.shiftRight_zero, Nat.add_zero, readLE]
    have hlt : (byteAt m a).toNat < 256 := (byteAt m a).toBitVec.isLt
    apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change ((byteAt m a).toNat + 256 * readLE m (a + 1) w) % 256 = (byteAt m a).toNat
    omega
  | w + 1, i + 1, hi => by
    have ih := byteAt_eq_readLE_shift m (a + 1) w i (by omega)
    have hdiv : readLE m a (w + 1) >>> (8 * (i + 1)) = readLE m (a + 1) w >>> (8 * i) := by
      rw [readLE, show 8 * (i + 1) = 8 + 8 * i by omega, Nat.shiftRight_add]
      have hsh8 : ((byteAt m a).toNat + 256 * readLE m (a + 1) w) >>> 8 = readLE m (a + 1) w := by
        rw [Nat.shiftRight_eq_div_pow, show 2 ^ 8 = 256 by decide]
        have hlt : (byteAt m a).toNat < 256 := (byteAt m a).toBitVec.isLt
        omega
      rw [hsh8]
    rw [hdiv, ih, show a + 1 + i = a + (i + 1) by omega]

private theorem mem_eq_of_u64At_eq {m1 m2 : Lantern.Reference.Memory} {b : Nat}
    (h : u64At m1 b = u64At m2 b) {i : Nat} (hi : i < 8) :
    m1 (addr (b + i)) = m2 (addr (b + i)) := by
  have hb : byteAt m1 (b + i) = byteAt m2 (b + i) := by
    rw [← byteAt_eq_readLE_shift m1 b 8 i hi, ← byteAt_eq_readLE_shift m2 b 8 i hi]
    exact congrArg (fun v => UInt8.ofNat (v >>> (8 * i))) h
  exact congrArg UInt8.toBitVec hb

private theorem mem_eq_of_bytesAt_eq {m1 m2 : Lantern.Reference.Memory} {b n : Nat}
    (h : bytesAt m1 b n = bytesAt m2 b n) {i : Nat} (hi : i < n) :
    m1 (addr (b + i)) = m2 (addr (b + i)) := by
  have hl := congrArg (fun ba : ByteArray => ba.data.toList[i]?) h
  have h1 : (bytesAt m1 b n).data.toList[i]? = some (byteAt m1 (b + i)) := by
    simp [bytesAt, hi]
  have h2 : (bytesAt m2 b n).data.toList[i]? = some (byteAt m2 (b + i)) := by
    simp [bytesAt, hi]
  rw [h1, h2] at hl
  exact congrArg UInt8.toBitVec (Option.some.inj hl)

private theorem pub_seed_mem_eq {m1 m2 : Lantern.Reference.Memory} {a : Args}
    (hent1 : spec.entry m1 a)
    (hsame : ∀ p, spec.readable m1 a p → ¬spec.secret m1 a p → m1 p = m2 p) :
    (∀ j < 8, m1 (addr (a.epoch + j)) = m2 (addr (a.epoch + j))) ∧
    (∀ j < 4, m1 (addr (a.domain_type + j)) = m2 (addr (a.domain_type + j))) ∧
    (∀ p, Within a.state (Lantern.Reference.GetRandaoMix.beaconStateMinBytes a.preset) p → m1 p = m2 p) ∧
    u64At m1 a.epoch = u64At m2 a.epoch ∧
    seedMsgBytes m1 a = seedMsgBytes m2 a := by
  have hfitS := statePrefixFits (m := m1) hent1
  have ⟨_, _, _, hfitE, _, hfitD, _⟩ := hent1
  have hEp : ∀ j < 8, m1 (addr (a.epoch + j)) = m2 (addr (a.epoch + j)) := fun j hj =>
    hsame _ (Or.inr (Or.inl (by unfold Within Fits at *; rw [addr_toNat_eq (by omega)]; omega))) (by simp [spec, GetSeed.spec])
  have hDom : ∀ j < 4, m1 (addr (a.domain_type + j)) = m2 (addr (a.domain_type + j)) := fun j hj =>
    hsame _ (Or.inr (Or.inr (by unfold Within Fits at *; rw [addr_toNat_eq (by omega)]; omega))) (by simp [spec, GetSeed.spec])
  have hState : ∀ p, Within a.state (Lantern.Reference.GetRandaoMix.beaconStateMinBytes a.preset) p → m1 p = m2 p :=
    fun p hp => hsame p (statePrefixReadable (m := m1) hent1 hp) (by simp [spec, GetSeed.spec])
  have hU64 : u64At m1 a.epoch = u64At m2 a.epoch := by
    have b_eq : ∀ j < 8, byteAt m1 (a.epoch + j) = byteAt m2 (a.epoch + j) := fun j hj =>
      congrArg UInt8.ofBitVec (hEp j hj)
    simp only [u64At, readLE]
    have b0 := b_eq 0 (by omega); simp only [Nat.add_zero] at b0; have b1 := b_eq 1 (by omega)
    have b2 := b_eq 2 (by omega); have b3 := b_eq 3 (by omega); have b4 := b_eq 4 (by omega)
    have b5 := b_eq 5 (by omega); have b6 := b_eq 6 (by omega); have b7 := b_eq 7 (by omega)
    simp only [b0, b1, b2, b3, b4, b5, b6, b7]
  have hSeedMsg : seedMsgBytes m1 a = seedMsgBytes m2 a := by
    unfold seedMsgBytes domainTypeAt seedMixAt
    rw [hU64]
    have hDT : (Vector.ofFn fun i : Fin 4 => byteAt m1 (a.domain_type + i.val)) =
        Vector.ofFn fun i : Fin 4 => byteAt m2 (a.domain_type + i.val) := by
      congr 1; funext i; exact congrArg UInt8.ofBitVec (hDom i.val i.isLt)
    have hSM : (Vector.ofFn fun b : Fin 32 =>
          byteAt m1 (a.state + Lantern.Reference.GetRandaoMix.randaoMixesOffset a.preset +
            32 * (shiftedEpoch a.preset (u64At m2 a.epoch) % Lantern.Reference.GetRandaoMix.epochsPerHistoricalVector a.preset) + b.val)) =
        (Vector.ofFn fun b : Fin 32 =>
          byteAt m2 (a.state + Lantern.Reference.GetRandaoMix.randaoMixesOffset a.preset +
            32 * (shiftedEpoch a.preset (u64At m2 a.epoch) % Lantern.Reference.GetRandaoMix.epochsPerHistoricalVector a.preset) + b.val)) := by
      congr 1; funext b
      have hidx_lt : shiftedEpoch a.preset (u64At m2 a.epoch) %
          Lantern.Reference.GetRandaoMix.epochsPerHistoricalVector a.preset <
          Lantern.Reference.GetRandaoMix.epochsPerHistoricalVector a.preset :=
        Nat.mod_lt _ (by cases a.preset <;> decide)
      have hrm_le : Lantern.Reference.GetRandaoMix.randaoMixesOffset a.preset +
          32 * Lantern.Reference.GetRandaoMix.epochsPerHistoricalVector a.preset ≤
          Lantern.Reference.GetRandaoMix.beaconStateMinBytes a.preset := by
        cases a.preset <;> decide
      have hwin : Within a.state (Lantern.Reference.GetRandaoMix.beaconStateMinBytes a.preset)
          (addr (a.state + Lantern.Reference.GetRandaoMix.randaoMixesOffset a.preset +
            32 * (shiftedEpoch a.preset (u64At m2 a.epoch) % Lantern.Reference.GetRandaoMix.epochsPerHistoricalVector a.preset) + b.val)) := by
        have hlt64 : a.state + (Lantern.Reference.GetRandaoMix.randaoMixesOffset a.preset +
            32 * (shiftedEpoch a.preset (u64At m2 a.epoch) % Lantern.Reference.GetRandaoMix.epochsPerHistoricalVector a.preset) + b.val) < 2 ^ 64 := by
          unfold Fits at hfitS
          have hmul : 32 * (shiftedEpoch a.preset (u64At m2 a.epoch) % Lantern.Reference.GetRandaoMix.epochsPerHistoricalVector a.preset) + 32 ≤
              32 * Lantern.Reference.GetRandaoMix.epochsPerHistoricalVector a.preset := by omega
          omega
        unfold Within
        rw [show a.state + Lantern.Reference.GetRandaoMix.randaoMixesOffset a.preset +
            32 * (shiftedEpoch a.preset (u64At m2 a.epoch) % Lantern.Reference.GetRandaoMix.epochsPerHistoricalVector a.preset) + b.val =
            a.state + (Lantern.Reference.GetRandaoMix.randaoMixesOffset a.preset +
              32 * (shiftedEpoch a.preset (u64At m2 a.epoch) % Lantern.Reference.GetRandaoMix.epochsPerHistoricalVector a.preset) + b.val) by omega]
        rw [addr_toNat_eq hlt64]
        have hmul : 32 * (shiftedEpoch a.preset (u64At m2 a.epoch) % Lantern.Reference.GetRandaoMix.epochsPerHistoricalVector a.preset) + 32 ≤
            32 * Lantern.Reference.GetRandaoMix.epochsPerHistoricalVector a.preset := by omega
        omega
      exact congrArg UInt8.ofBitVec (hState _ hwin)
    rw [hDT, hSM]
  exact ⟨hEp, hDom, hState, hU64, hSeedMsg⟩

private theorem stack_of_off {e : SeedEnv}
    (hbound : e.bound = stackBoundVal)
    (hstk : 0x80000000 + stackBoundVal ≤ (e.cpu.reg 2#5).toNat ∧ (e.cpu.reg 2#5).toNat ≤ 0x100000000)
    (off : Nat) (hoff : off < 112) :
    stack e (e.cpu.reg 2#5 - 112#64 + BitVec.ofNat 64 off) := by
  have hnat := stack_add_toNat hstk off (by omega)
  unfold stack; rw [hbound, show (2 : Reg) = 2#5 from rfl, hnat]
  unfold stackBoundVal at *; omega

private theorem pred_dataBytes_prefix (e : SeedEnv)
    (hbound : e.bound = stackBoundVal)
    (hstk : 0x80000000 + stackBoundVal ≤ (e.cpu.reg 2#5).toNat ∧ (e.cpu.reg 2#5).toNat ≤ 0x100000000)
    {a : Args} (hfitE : Fits a.epoch 8) (p : Preset) :
    dataBytes e true (prefixEvents p e.layout.caller (e.cpu.reg 2#5) (addr a.epoch)) = [] ∧
    (∀ q ∈ dataBytes e false (prefixEvents p e.layout.caller (e.cpu.reg 2#5) (addr a.epoch)), Within a.epoch 8 q) ∧
    calls e (prefixEvents p e.layout.caller (e.cpu.reg 2#5) (addr a.epoch)) = [] ∧
    stackUse e (prefixEvents p e.layout.caller (e.cpu.reg 2#5) (addr a.epoch)) ≤ stackBoundVal ∧
    (prefixEvents p e.layout.caller (e.cpu.reg 2#5) (addr a.epoch)).length = 6 := by
  have hnil96 : ∀ j < 8, stack e ((e.cpu.reg 2#5 - 112#64 + 96#64) + BitVec.ofNat 64 j) := fun j hj => by
    rw [BitVec.add_assoc, show (96#64 : Addr) = BitVec.ofNat 64 96 from rfl, bv_ofNat_add]
    exact stack_of_off hbound hstk (96 + j) (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [dataBytes, prefixEvents, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.nil_append, List.filter_cons, List.filter_nil, List.filter_append,
        show ((false : Bool) == true) = false from rfl, show ((true : Bool) == true) = true from rfl,
        Bool.false_eq_true, ↓reduceIte]
    dsimp only [DataAccess.addresses]
    exact filter_stack_range_eq_nil e (e.cpu.reg 2#5 - 112#64 + 96#64) 8 hnil96
  · intro q hq
    simp only [dataBytes, prefixEvents, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.nil_append, List.filter_cons, List.filter_nil, List.filter_append,
        show ((false : Bool) == false) = true from rfl, show ((true : Bool) == false) = false from rfl,
        Bool.false_eq_true, ↓reduceIte] at hq
    dsimp only [DataAccess.addresses] at hq
    simp only [List.mem_filter, List.mem_map, List.mem_range] at hq
    rcases hq with ⟨⟨j, hj, rfl⟩, _⟩
    exact addr_within_sub hfitE (off := 0) (by omega) hj
  · simp [calls, prefixEvents]
  · apply stackUse_le_of_all
    intro ev hev
    have hsp1_use : (e.cpu.reg 2 - (e.cpu.reg 2#5 - 112#64)).toNat ≤ stackBoundVal := by
      have h112 := (stack_ge_bound hstk).2
      rw [show (2 : Reg) = 2#5 from rfl, BitVec.toNat_sub, h112]
      unfold stackBoundVal at hstk ⊢; omega
    simp only [prefixEvents, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl
    · simp [show (2 : Reg) = 2#5 from rfl, stackBoundVal]
    all_goals exact hsp1_use
  · rfl

private theorem pred_ovTail (e : SeedEnv)
    (hbound : e.bound = stackBoundVal)
    (hstk : 0x80000000 + stackBoundVal ≤ (e.cpu.reg 2#5).toNat ∧ (e.cpu.reg 2#5).toNat ≤ 0x100000000) :
    (∀ w, dataBytes e w (ovTailEvents e.layout.caller (e.cpu.reg 2#5)) = []) ∧
    calls e (ovTailEvents e.layout.caller (e.cpu.reg 2#5)) = [] ∧
    stackUse e (ovTailEvents e.layout.caller (e.cpu.reg 2#5)) ≤ stackBoundVal ∧
    (ovTailEvents e.layout.caller (e.cpu.reg 2#5)).length = 4 := by
  have hnil96 : ∀ j < 8, stack e ((e.cpu.reg 2#5 - 112#64 + 96#64) + BitVec.ofNat 64 j) := fun j hj => by
    rw [BitVec.add_assoc, show (96#64 : Addr) = BitVec.ofNat 64 96 from rfl, bv_ofNat_add]
    exact stack_of_off hbound hstk (96 + j) (by omega)
  refine ⟨fun w => ?_, ?_, ?_, ?_⟩
  · cases w
    · simp only [dataBytes, ovTailEvents, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.nil_append, List.filter_cons, List.filter_nil,
        show ((false : Bool) == false) = true from rfl, ↓reduceIte]
      dsimp only [DataAccess.addresses]
      exact filter_stack_range_eq_nil e (e.cpu.reg 2#5 - 112#64 + 96#64) 8 hnil96
    · simp [dataBytes, ovTailEvents]
  · simp [calls, ovTailEvents]
  · apply stackUse_le_of_all
    intro ev hev
    have hsp1_use : (e.cpu.reg 2 - (e.cpu.reg 2#5 - 112#64)).toNat ≤ stackBoundVal := by
      have h112 := (stack_ge_bound hstk).2
      rw [show (2 : Reg) = 2#5 from rfl, BitVec.toNat_sub, h112]
      unfold stackBoundVal at hstk ⊢; omega
    simp only [ovTailEvents, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl
    · exact hsp1_use
    · exact hsp1_use
    · exact hsp1_use
    · simp [show (2 : Reg) = 2#5 from rfl, stackBoundVal]
  · simp [ovTailEvents]

private theorem pred_preMix (e : SeedEnv)
    (hcallee : e.calleeName = fun a =>
      if a == e.layout.mix then "lantern_get_randao_mix"
      else if a == e.layout.short then "lantern_sha256_short"
      else if a == e.layout.crypto then "crypto_sha256"
      else "")
    (hbound : e.bound = stackBoundVal)
    (hstk : 0x80000000 + stackBoundVal ≤ (e.cpu.reg 2#5).toNat ∧ (e.cpu.reg 2#5).toNat ≤ 0x100000000)
    {a : Args} (hfitD : Fits a.domain_type 4) :
    dataBytes e true (preMixEvents e.layout (e.cpu.reg 2#5) (addr a.domain_type)) = [] ∧
    (∀ q ∈ dataBytes e false (preMixEvents e.layout (e.cpu.reg 2#5) (addr a.domain_type)), Within a.domain_type 4 q) ∧
    calls e (preMixEvents e.layout (e.cpu.reg 2#5) (addr a.domain_type)) = ["lantern_get_randao_mix"] ∧
    stackUse e (preMixEvents e.layout (e.cpu.reg 2#5) (addr a.domain_type)) ≤ stackBoundVal ∧
    (preMixEvents e.layout (e.cpu.reg 2#5) (addr a.domain_type)).length = 12 := by
  have hnil : ∀ off sz, off + sz ≤ 112 →
      ((List.range sz).map fun j => (e.cpu.reg 2#5 - 112#64 + BitVec.ofNat 64 off) + BitVec.ofNat 64 j).filter
        (fun p => !decide (stack e p) && !decide (image e p)) = [] := by
    intro off sz hfit
    apply filter_stack_range_eq_nil; intro j hj
    rw [BitVec.add_assoc, bv_ofNat_add]
    exact stack_of_off hbound hstk (off + j) (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have _ := hnil 0 1 (by omega)
    unfold dataBytes
    rw [List.filter_eq_nil_iff]; intro p hp
    rcases List.mem_flatMap.mp hp with ⟨acc, hacc_f, hpad⟩
    rcases List.mem_flatMap.mp (List.mem_filter.mp hacc_f).1 with ⟨ev, hev, hacc⟩
    have hw := (List.mem_filter.mp hacc_f).2
    simp only [preMixEvents, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc <;>
      subst hacc <;>
      simp at hw <;>
      (simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hpad;
       rcases hpad with ⟨j, hj, rfl⟩)
    · rw [BitVec.add_assoc, show (48#64 : Addr) = BitVec.ofNat 64 48 from rfl, bv_ofNat_add]
      simp [stack_of_off hbound hstk (48 + j) (by omega)]
    · rw [BitVec.add_assoc, show (56#64 : Addr) = BitVec.ofNat 64 56 from rfl, bv_ofNat_add]
      simp [stack_of_off hbound hstk (56 + j) (by omega)]
    · simp [stack_of_off hbound hstk j (by omega)]
    · rw [BitVec.add_assoc, show (4#64 : Addr) = BitVec.ofNat 64 4 from rfl, bv_ofNat_add]
      simp [stack_of_off hbound hstk (4 + j) (by omega)]
    · rw [BitVec.add_assoc, show (8#64 : Addr) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]
      simp [stack_of_off hbound hstk (8 + j) (by omega)]
  · intro q hq
    simp only [dataBytes, preMixEvents, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.nil_append, List.filter_cons, List.filter_nil, List.filter_append,
      show ((false : Bool) == false) = true from rfl, show ((true : Bool) == false) = false from rfl,
      Bool.false_eq_true, ↓reduceIte, DataAccess.addresses] at hq
    simp only [List.mem_filter, List.mem_map, List.mem_range] at hq
    rcases hq with ⟨⟨j, hj, rfl⟩, _⟩
    unfold Within Fits at *
    rw [addr_add_nat a.domain_type j (by omega), addr_toNat_eq (by omega)]
    omega
  · simp [calls, preMixEvents, hcallee]
  · apply stackUse_le_of_all
    intro ev hev
    have hsp1_use : (e.cpu.reg 2 - (e.cpu.reg 2#5 - 112#64)).toNat ≤ stackBoundVal := by
      have h112 := (stack_ge_bound hstk).2
      rw [show (2 : Reg) = 2#5 from rfl, BitVec.toNat_sub, h112]
      unfold stackBoundVal at hstk ⊢; omega
    simp only [preMixEvents, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hsp1_use
  · simp [preMixEvents]

private theorem pred_copy_shaSetup_epilogue (e : SeedEnv)
    (hLayout : Placement e.layout)
    (hcallee : e.calleeName = fun a =>
      if a == e.layout.mix then "lantern_get_randao_mix"
      else if a == e.layout.short then "lantern_sha256_short"
      else if a == e.layout.crypto then "crypto_sha256"
      else "")
    (hbound : e.bound = stackBoundVal)
    (hstk : 0x80000000 + stackBoundVal ≤ (e.cpu.reg 2#5).toNat ∧ (e.cpu.reg 2#5).toNat ≤ 0x100000000) :
    (∀ w, dataBytes e w (copyLoopEvents e.layout.caller (e.cpu.reg 2#5 - 112#64)) = []) ∧
    calls e (copyLoopEvents e.layout.caller (e.cpu.reg 2#5 - 112#64)) = [] ∧
    stackUse e (copyLoopEvents e.layout.caller (e.cpu.reg 2#5 - 112#64)) ≤ stackBoundVal ∧
    (copyLoopEvents e.layout.caller (e.cpu.reg 2#5 - 112#64)).length = 16 ∧
    (∀ w, dataBytes e w (shaSetupEvents e.layout (e.cpu.reg 2#5 - 112#64)) = []) ∧
    calls e (shaSetupEvents e.layout (e.cpu.reg 2#5 - 112#64)) = ["lantern_sha256_short"] ∧
    stackUse e (shaSetupEvents e.layout (e.cpu.reg 2#5 - 112#64)) ≤ stackBoundVal ∧
    (shaSetupEvents e.layout (e.cpu.reg 2#5 - 112#64)).length = 7 ∧
    (∀ w, dataBytes e w (epilogueEvents e.layout.caller (e.cpu.reg 2#5)) = []) ∧
    calls e (epilogueEvents e.layout.caller (e.cpu.reg 2#5)) = [] ∧
    stackUse e (epilogueEvents e.layout.caller (e.cpu.reg 2#5)) ≤ stackBoundVal ∧
    (epilogueEvents e.layout.caller (e.cpu.reg 2#5)).length = 3 := by
  have hnil : ∀ off sz, off + sz ≤ 112 →
      ((List.range sz).map fun j => (e.cpu.reg 2#5 - 112#64 + BitVec.ofNat 64 off) + BitVec.ofNat 64 j).filter
        (fun p => !decide (stack e p) && !decide (image e p)) = [] := fun off sz hfit => by
    apply filter_stack_range_eq_nil; intro j hj
    rw [BitVec.add_assoc, bv_ofNat_add]
    exact stack_of_off hbound hstk (off + j) (by omega)
  have hsp1_use : (e.cpu.reg 2 - (e.cpu.reg 2#5 - 112#64)).toNat ≤ stackBoundVal := by
    have h112 := (stack_ge_bound hstk).2
    rw [show (2 : Reg) = 2#5 from rfl, BitVec.toNat_sub, h112]
    unfold stackBoundVal at hstk ⊢; omega
  have hShortNeMix : e.layout.short ≠ e.layout.mix :=
    fun h => (ne_of_gt hLayout.mix_lt_short) (congrArg BitVec.toNat h)
  refine ⟨fun w => ?_, ?_, ?_, by simp [copyLoopEvents, copyPairEvents]; decide, fun w => ?_, ?_, ?_, by simp [shaSetupEvents], fun w => ?_, ?_, ?_, by simp [epilogueEvents]⟩
  · unfold dataBytes copyLoopEvents
    rw [List.filter_eq_nil_iff]
    intro p hp
    rcases List.mem_flatMap.mp hp with ⟨acc, hacc_f, hpad⟩
    rcases List.mem_flatMap.mp (List.mem_filter.mp hacc_f).1 with ⟨ev, hev, hacc⟩
    rcases List.mem_flatMap.mp hev with ⟨k, hk, hmem⟩
    rw [List.mem_range] at hk
    simp only [copyPairEvents, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc; subst hacc
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hpad
      rcases hpad with ⟨j, hj, rfl⟩
      rw [BitVec.add_assoc, bv_ofNat_add]
      simp [stack_of_off hbound hstk (64 + 4 * k + j) (by omega)]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc; subst hacc
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hpad
      rcases hpad with ⟨j, hj, rfl⟩
      rw [BitVec.add_assoc, bv_ofNat_add]
      simp [stack_of_off hbound hstk (12 + 4 * k + j) (by omega)]
  · unfold calls copyLoopEvents
    rw [List.filterMap_eq_nil_iff]
    intro ev hev
    simp only [List.mem_flatMap, List.mem_range, copyPairEvents, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with ⟨_, _, rfl | rfl⟩ <;> rfl
  · apply stackUse_le_of_all
    intro ev hev
    simp only [copyLoopEvents, List.mem_flatMap, List.mem_range, copyPairEvents, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with ⟨_, _, rfl | rfl⟩ <;> exact hsp1_use
  · cases w
    · simp only [dataBytes, shaSetupEvents, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.nil_append]
      exact hnil 56 8 (by omega)
    · simp only [dataBytes, shaSetupEvents, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.nil_append]
      exact hnil 48 8 (by omega)
  · simp [calls, shaSetupEvents, hcallee, hShortNeMix]
  · apply stackUse_le_of_all
    intro ev hev
    simp only [shaSetupEvents, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hsp1_use
  · cases w
    · simp only [dataBytes, epilogueEvents, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.filter_cons, List.filter_nil,
        show ((false : Bool) == false) = true from rfl, ↓reduceIte, DataAccess.addresses]
      exact hnil 96 8 (by omega)
    · simp [dataBytes, epilogueEvents]
  · simp [calls, epilogueEvents]
  · apply stackUse_le_of_all
    intro ev hev
    simp only [epilogueEvents, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl
    · exact hsp1_use
    · exact hsp1_use
    · simp [show (2 : Reg) = 2#5 from rfl, stackBoundVal]

private structure FullSummary (e : SeedEnv)
    (m : Lantern.Reference.Memory) (a : Args) where
  mf : SailMachine
  f : CPU
  evs : List Event
  walk : SailWalk e.layout e.sail e.cpu mf f evs
  guar : spec.Guarantees .riscv64 stepBound (machine.stack e) m a (project e f evs)
  ret : machine.returned e ⟨mf, f⟩
  board : ScalarBoard mf
  agrees : StateAgrees ramWindowPred mf f
  isOv : u64At m a.epoch + epochsPerHistoricalVector a.preset ≥ 2 ^ 64 →
    evs = prefixEvents a.preset e.layout.caller (e.cpu.reg 2#5) (addr a.epoch) ++ ovTailEvents e.layout.caller (e.cpu.reg 2#5)
  noOvNorm : u64At m a.epoch + epochsPerHistoricalVector a.preset < 2 ^ 64 →
    ∃ r : NormalResult e m a,
      evs = prefixEvents a.preset e.layout.caller (e.cpu.reg 2#5) (addr a.epoch) ++
        preMixEvents e.layout (e.cpu.reg 2#5) (addr a.domain_type) ++
        r.evsMix ++
        copyLoopEvents e.layout.caller (e.cpu.reg 2#5 - 112#64) ++
        shaSetupEvents e.layout (e.cpu.reg 2#5 - 112#64) ++
        r.evsSha ++
        epilogueEvents e.layout.caller (e.cpu.reg 2#5)

private theorem exec_full {e : SeedEnv}
    {m : Lantern.Reference.Memory} {a : Args}
    (hent : spec.entry m a) (hadm : machine.admissible e m a) :
    Nonempty (FullSummary e m a) := by
  have hr : RunEnv e m a := ⟨hadm.1, hadm.2, hent⟩
  have hfix := hadm.1
  have hadm' := hadm.2
  rcases hfix with ⟨hLayout, hcallee, _, _, hPlacedEq, _, _, _, _⟩
  have hplaced0 : RAMWindow e.base e.textBytes := hPlacedEq ▸ hadm'.placed
  have hbound : e.bound = stackBoundVal := hadm'.stackBound
  have hstkBounds : 0x80000000 + stackBoundVal ≤ (e.cpu.reg 2#5).toNat ∧ (e.cpu.reg 2#5).toNat ≤ 0x100000000 := by
    have h := hadm'.stackRAM
    change 0x80000000 + stackBoundVal ≤ (e.cpu.reg 2).toNat ∧ (e.cpu.reg 2).toNat ≤ 0x100000000 at h
    simpa [show (2 : Reg) = 2#5 from rfl] using h
  have hfitE := hent.2.2.2.1
  have hfitD := hent.2.2.2.2.2.1
  obtain ⟨mp, sp_p, hb, hag, hpfx, hpfxWalk⟩ := run_prefix hr
  obtain ⟨hPreW, hPreR, hPreC, hPreS, hPreL⟩ := pred_dataBytes_prefix e hbound hstkBounds hfitE a.preset
  by_cases hov : u64At m a.epoch + epochsPerHistoricalVector a.preset ≥ 2 ^ 64
  · obtain ⟨mf, f, hbf, hagf, hOvWalk, hf_pc, hf_a0, hf_pres, hf_out⟩ := eval_ov hr hb hag hpfx hov
    have hWalk := hpfxWalk mf f _ hOvWalk
    obtain ⟨hOvDB, hOvC, hOvS, hOvL⟩ := pred_ovTail e hbound hstkBounds
    have hGuar : spec.Guarantees .riscv64 stepBound (machine.stack e) m a
        (project e f (prefixEvents a.preset e.layout.caller (e.cpu.reg 2#5) (addr a.epoch) ++ ovTailEvents e.layout.caller (e.cpu.reg 2#5))) := by
      have hEthOv := ethLibSeed_eq_overflow m a hov
      refine
        { result := by
            dsimp only [spec, GetSeed.spec, result, project]
            rw [hEthOv, show (10 : Reg) = 10#5 from rfl, hf_a0]
            refine ⟨rfl, fun p hp => hf_out p (fun hst => (hadm'.stackApart p hst).2.2 hp)⟩
          writes := fun p hp => by
            dsimp only [project] at hp
            rw [dataBytes_append, hPreW, hOvDB true] at hp; cases hp
          reads := fun p hp => by
            dsimp only [project] at hp
            rw [dataBytes_append, hOvDB false, List.append_nil] at hp
            exact Or.inl (Or.inr (Or.inl (hPreR p hp)))
          unchanged := fun p _ _ hns => hf_out p hns
          rollback := fun _ p hp => by cases hp
          noFailedEffects := fun _ => rfl
          calls := fun c hc => by
            dsimp only [project] at hc
            rw [calls_append, hPreC, hOvC] at hc; cases hc
          stack := by
            dsimp only [project]
            rw [stackUse_append]
            exact max_le hPreS hOvS
          steps := by
            dsimp only [project]
            rw [List.length_append, hPreL, hOvL]
            unfold stepBound
            cases a.preset <;> dsimp only <;> omega
          effects := rfl }
    have hRet : machine.returned e ⟨mf, f⟩ := ⟨hf_pc, hf_pres⟩
    exact ⟨⟨mf, f, _, hWalk, hGuar, hRet, hbf, hagf, fun _ => rfl, fun hn => absurd hn (by omega)⟩⟩
  · have hnoOv : u64At m a.epoch + epochsPerHistoricalVector a.preset < 2 ^ 64 := by omega
    obtain ⟨r⟩ := eval_noOv hr hb hag hpfx hpfxWalk hnoOv
    obtain ⟨hpmW, hpmR, hpmC, hpmS, hpmL⟩ := pred_preMix e hcallee hbound hstkBounds hfitD
    obtain ⟨hcpDB, hcpC, hcpS, hcpL, hssDB, hssC, hssS, hssL, hepDB, hepC, hepS, hepL⟩ :=
      pred_copy_shaSetup_epilogue e hLayout hcallee hbound hstkBounds
    obtain ⟨hMixEnt, hMixImg, hMixAdm⟩ := mixEnv_ready hr r.hbPreMix r.hagPreMix r.hpm
    have hMixExec : (Lantern.RISCV64.lantern_get_randao_mix.machine).exec
        (mkMixEnv e a.preset r.mPreMix r.sPreMix) ⟨r.mMix, r.sMix⟩
        (project (mkMixEnv e a.preset r.mPreMix r.sPreMix) r.sMix r.evsMix) :=
      ⟨r.evsMix, r.hMixWalk, rfl⟩
    have hMixEquiv := Lantern.RISCV64.lantern_get_randao_mix.equal
        (mkMixEnv e a.preset r.mPreMix r.sPreMix) r.sPreMix.mem (mixArgs a (e.cpu.reg 2#5 - 112#64))
        hMixEnt ⟨hMixImg, hMixAdm⟩
    have ⟨hGuarMix, _⟩ := hMixEquiv.2 _ _ hMixExec
    obtain ⟨hShaEnt, hShaFix, hShaAdm⟩ := shaEnv_ready hr r.hbPreSha r.hagPreSha r.hsp
    have hShaExec : (Lantern.RISCV64.lantern_sha256_short.machine).exec
        (mkShaEnv e r.mPreSha r.sPreSha) ⟨r.mSha, r.sSha⟩
        (project (mkShaEnv e r.mPreSha r.sPreSha) r.sSha r.evsSha) :=
      ⟨r.evsSha, r.hShaWalk, rfl⟩
    have hShaEquiv := Lantern.RISCV64.lantern_sha256_short.equal
        (mkShaEnv e r.mPreSha r.sPreSha) r.sPreSha.mem (shaArgs a (e.cpu.reg 2#5 - 112#64))
        hShaEnt ⟨hShaFix, hShaAdm⟩
    have ⟨hGuarSha, _⟩ := hShaEquiv.2 _ _ hShaExec
    have hMixW_nil : dataBytes e true r.evsMix = [] := by
      rw [List.eq_nil_iff_forall_not_mem]
      intro p hp
      rw [r.hdataMix true, List.mem_filter] at hp
      have hp_wr : randaoMixSpec.writable r.sPreMix.mem (mixArgs a (e.cpu.reg 2#5 - 112#64)) p := by
        rcases hGuarMix.writes p hp.1 with h | h
        · exact h
        · cases h
      have hst : stack e p := by
        dsimp only [randaoMixSpec, Lantern.Reference.GetRandaoMix.spec, Lantern.Reference.GetRandaoMix.writable, mixArgs] at hp_wr
        have h64_nat : (e.cpu.reg 2#5 - 112#64 + 64#64).toNat = (e.cpu.reg 2#5).toNat - 112 + 64 :=
          stack_add_toNat hstkBounds 64 (by omega)
        unfold Within at hp_wr; rw [h64_nat] at hp_wr
        unfold stack; rw [hbound, show (2 : Reg) = 2#5 from rfl]; unfold stackBoundVal at *; omega
      simp [hst] at hp
    have hMixR_sub : ∀ p ∈ dataBytes e false r.evsMix, Within a.state (Lantern.Reference.GetRandaoMix.beaconStateMinBytes a.preset) p := by
      intro p hp
      rw [r.hdataMix false, List.mem_filter] at hp
      have hns : ¬stack e p := by
        by_contra hst; simp [hst] at hp
      rcases hGuarMix.reads p hp.1 with h | h | h
      · rcases h with hst_s | hst_ep
        · exact hst_s
        · exfalso; apply hns
          dsimp only [Lantern.Reference.GetRandaoMix.readable, mixArgs] at hst_ep
          have h48_nat : (e.cpu.reg 2#5 - 112#64 + 48#64).toNat = (e.cpu.reg 2#5).toNat - 112 + 48 :=
            stack_add_toNat hstkBounds 48 (by omega)
          unfold Within at hst_ep; rw [h48_nat] at hst_ep
          unfold stack; rw [hbound, show (2 : Reg) = 2#5 from rfl]; unfold stackBoundVal at *; omega
      · exfalso; apply hns
        change Within (e.cpu.reg 2#5 - 112#64 + 64#64).toNat 32 p at h
        have h64_nat : (e.cpu.reg 2#5 - 112#64 + 64#64).toNat = (e.cpu.reg 2#5).toNat - 112 + 64 :=
          stack_add_toNat hstkBounds 64 (by omega)
        unfold Within at h; rw [h64_nat] at h
        unfold stack; rw [hbound, show (2 : Reg) = 2#5 from rfl]; unfold stackBoundVal at *; omega
      · cases h
    have hShaW_sub : ∀ p ∈ dataBytes e true r.evsSha, Within a.out 32 p := by
      intro p hp
      rw [r.hdataSha true, List.mem_filter] at hp
      rcases hGuarSha.writes p hp.1 with h | h
      · exact h
      · cases h
    have hShaR_sub : ∀ p ∈ dataBytes e false r.evsSha, Within a.out 32 p := by
      intro p hp
      rw [r.hdataSha false, List.mem_filter] at hp
      have hns : ¬stack e p := by
        by_contra hst; simp [hst] at hp
      rcases hGuarSha.reads p hp.1 with h | h | h
      · exfalso; apply hns
        have hCount := r.hsp.count
        change Within (e.cpu.reg 2#5 - 112#64).toNat
            (u64At r.sPreSha.mem (e.cpu.reg 2#5 - 112#64 + 48#64).toNat) p ∨
          Within (e.cpu.reg 2#5 - 112#64 + 48#64).toNat 8 p at h
        rw [hCount] at h
        rcases h with hmsg | hlen
        · exact sha_msg_in_caller_stack hbound hstkBounds hmsg
        · unfold Within at hlen
          rw [stack_add_toNat hstkBounds 48 (by decide)] at hlen
          unfold stack
          rw [hbound, show (2 : Reg) = 2#5 from rfl]
          unfold stackBoundVal
          omega
      · exact h
      · cases h
    have hGuar : spec.Guarantees .riscv64 stepBound (machine.stack e) m a (project e r.f r.evs) := by
      have hEthOk := ethLibSeed_eq_ok m a hnoOv
      refine
        { result := by
            dsimp only [spec, GetSeed.spec, result, project]
            rw [hEthOk, show (10 : Reg) = 10#5 from rfl, r.ha0]
            obtain ⟨seed', hEth', hHold⟩ := r.hres
            rw [hEthOk] at hEth'
            have heq := Except.ok.inj hEth'
            subst heq
            exact ⟨rfl, hHold⟩
          writes := fun p hp => by
            dsimp only [project] at hp
            rw [r.hevs] at hp
            simp only [dataBytes_append, hPreW, hpmW, hMixW_nil, hcpDB true, hssDB true, hepDB true,
              List.nil_append, List.append_nil] at hp
            exact Or.inl (hShaW_sub p hp)
          reads := fun p hp => by
            dsimp only [project] at hp
            rw [r.hevs] at hp
            simp only [dataBytes_append, hcpDB false, hssDB false, hepDB false,
              List.append_nil, List.mem_append] at hp
            rcases hp with ((h1 | h2) | h3) | h4
            · exact Or.inl (Or.inr (Or.inl (hPreR p h1)))
            · exact Or.inl (Or.inr (Or.inr (hpmR p h2)))
            · exact Or.inl (statePrefixReadable (m := m) hent (hMixR_sub p h3))
            · exact Or.inr (Or.inl (hShaR_sub p h4))
          unchanged := fun p hnw _ hns => r.hout p hnw hns
          rollback := fun _ p hp => by cases hp
          noFailedEffects := fun _ => rfl
          calls := fun c hc => by
            dsimp only [project] at hc
            rw [r.hevs] at hc
            simp only [calls_append, hPreC, hpmC, r.hcallsMix, hcpC, hssC, hepC,
              List.nil_append, List.append_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with (rfl | rfl) | hsha
            · simp [spec, GetSeed.spec]
            · simp [spec, GetSeed.spec]
            · rw [r.hcallsSha] at hsha
              have hc_sha := hGuarSha.calls c hsha
              simp only [Lantern.Reference.Sha256Short.spec, List.mem_cons, List.not_mem_nil, or_false] at hc_sha
              subst hc_sha
              simp [spec, GetSeed.spec]
          stack := by
            dsimp only [project]
            rw [r.hevs]
            simp only [stackUse_append]
            exact max_le (max_le (max_le (max_le (max_le (max_le hPreS hpmS) r.hstkMix) hcpS) hssS) r.hstkSha) hepS
          steps := by
            dsimp only [project]
            rw [r.hevs]
            simp only [List.length_append, hPreL, hpmL, hcpL, hssL, hepL]
            have hsm := r.hstepsMix
            have hss := r.hstepsSha
            unfold stepBound
            cases hp : a.preset <;> simp only [hp] at hsm ⊢ <;> omega
          effects := rfl }
    have hRet : machine.returned e ⟨r.mf, r.f⟩ := ⟨r.hpc, r.hpres⟩
    exact ⟨⟨r.mf, r.f, r.evs, r.hwalk, hGuar, hRet, r.board, r.agrees, fun hov => absurd hnoOv (by omega), fun _ => ⟨r, r.hevs⟩⟩⟩

theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a hent hadm
  change SeedEnv at e
  obtain ⟨sum⟩ := exec_full hent hadm
  have hwalkEq := hadm.1.2.2.2.2.2.2.2.2
  refine ⟨⟨⟨sum.mf, sum.f⟩, project e sum.f sum.evs, ⟨sum.evs, by rw [hwalkEq]; exact sum.walk, rfl⟩⟩, ?_⟩
  rintro ⟨mf', f'⟩ run ⟨evs', hExec', rfl⟩
  rw [hwalkEq] at hExec'
  have hmix_ne_sha : e.layout.mix ≠ e.layout.short :=
    fun h => (ne_of_lt hadm.1.1.mix_lt_short) (congrArg BitVec.toNat h)
  obtain ⟨hmf, hf, hevs⟩ := SailWalk.unique hmix_ne_sha sum.walk hExec'
  have hret' : machine.returned e ⟨mf', f'⟩ := by
    obtain ⟨hpc, hpr⟩ := sum.ret
    exact ⟨by rw [← hf]; exact hpc, fun r hr => by rw [← hf]; exact hpr r hr⟩
  rw [← hf, ← hevs]
  exact ⟨sum.guar, hret'⟩

/-- A caller can resume on the actual Sail state returned by either seed path. -/
theorem resume {e : SeedEnv} {m : Lantern.Reference.Memory} {a : Args}
    {mf : SailMachine} {f : CPU} {evs : List Event}
    (hent : spec.entry m a) (hadm : machine.admissible e m a)
    (walk : SailWalk e.layout e.sail e.cpu mf f evs) :
    ScalarBoard mf ∧ StateAgrees ramWindowPred mf f := by
  obtain ⟨sum⟩ := exec_full hent hadm
  have ne : e.layout.mix ≠ e.layout.short :=
    fun h => (ne_of_lt hadm.1.1.mix_lt_short) (congrArg BitVec.toNat h)
  obtain ⟨rfl,rfl,_⟩ := SailWalk.unique ne sum.walk walk
  exact ⟨sum.board,sum.agrees⟩

/- Instruction and memory events are insensitive to unused argument registers. -/
set_option maxRecDepth 24000 in
theorem pairedEvents {e₁ e₂ : SeedEnv} {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    {u v : SailMachine} {s t : CPU} {l k : List Event}
    (hent1 : spec.entry m₁ a) (hent2 : spec.entry m₂ a)
    (hadm1 : machine.admissible e₁ m₁ a) (hadm2 : machine.admissible e₂ m₂ a)
    (hLayoutEq : e₁.layout = e₂.layout) (hsp_eq : e₁.cpu.reg 2#5 = e₂.cpu.reg 2#5)
    (hU64Eq : u64At m₁ a.epoch = u64At m₂ a.epoch)
    (x : SailWalk e₁.layout e₁.sail e₁.cpu u s l)
    (y : SailWalk e₂.layout e₂.sail e₂.cpu v t k) : l = k := by
  obtain ⟨s1⟩ := exec_full hent1 hadm1
  obtain ⟨s2⟩ := exec_full hent2 hadm2
  have hne1 : e₁.layout.mix ≠ e₁.layout.short :=
    fun h => (ne_of_lt hadm1.1.1.mix_lt_short) (congrArg BitVec.toNat h)
  have hne2 : e₂.layout.mix ≠ e₂.layout.short :=
    fun h => (ne_of_lt hadm2.1.1.mix_lt_short) (congrArg BitVec.toNat h)
  rw [(SailWalk.unique hne1 x s1.walk).2.2,(SailWalk.unique hne2 y s2.walk).2.2]
  by_cases hov : u64At m₁ a.epoch + epochsPerHistoricalVector a.preset ≥ 2 ^ 64
  · rw [s1.isOv hov,s2.isOv (by rw [← hU64Eq]; exact hov),hLayoutEq,hsp_eq]
  · have hno1 : u64At m₁ a.epoch + epochsPerHistoricalVector a.preset < 2 ^ 64 := by omega
    have hno2 : u64At m₂ a.epoch + epochsPerHistoricalVector a.preset < 2 ^ 64 := by rw [← hU64Eq]; exact hno1
    obtain ⟨nr1, hnevs1⟩ := s1.noOvNorm hno1
    obtain ⟨nr2, hnevs2⟩ := s2.noOvNorm hno2
    have hhr1 : RunEnv e₁ m₁ a := ⟨hadm1.1, hadm1.2, hent1⟩
    have hhr2 : RunEnv e₂ m₂ a := ⟨hadm2.1, hadm2.2, hent2⟩
    obtain ⟨hMixEnt1, hMixImg1, hMixAdm1⟩ := mixEnv_ready hhr1 nr1.hbPreMix nr1.hagPreMix nr1.hpm
    obtain ⟨hMixEnt2, hMixImg2, hMixAdm2⟩ := mixEnv_ready hhr2 nr2.hbPreMix nr2.hagPreMix nr2.hpm
    have hm := Lantern.RISCV64.lantern_get_randao_mix.pairedEvents
      (e := mkMixEnv e₁ a.preset nr1.mPreMix nr1.sPreMix)
      (d := mkMixEnv e₂ a.preset nr2.mPreMix nr2.sPreMix)
      hMixEnt1 (by rw [hsp_eq]; exact hMixEnt2)
      ⟨hMixImg1,hMixAdm1⟩ (by rw [hsp_eq]; exact ⟨hMixImg2,hMixAdm2⟩)
      (by simp [mkMixEnv,hLayoutEq])
      (by dsimp only [mkMixEnv]; rw [nr1.hpm.sp,nr2.hpm.sp,hsp_eq])
      (by dsimp only [mixArgs]; rw [nr1.hpm.slotEpoch,hsp_eq,nr2.hpm.slotEpoch,hU64Eq])
      nr1.hMixWalk nr2.hMixWalk
    obtain ⟨hShaEnt1, hShaFix1, hShaAdm1⟩ := shaEnv_ready hhr1 nr1.hbPreSha nr1.hagPreSha nr1.hsp
    obtain ⟨hShaEnt2, hShaFix2, hShaAdm2⟩ := shaEnv_ready hhr2 nr2.hbPreSha nr2.hagPreSha nr2.hsp
    have hs := Lantern.RISCV64.lantern_sha256_short.pairedEvents_atLength
      (e₁ := mkShaEnv e₁ nr1.mPreSha nr1.sPreSha) (e₂ := mkShaEnv e₂ nr2.mPreSha nr2.sPreSha)
      (evs1 := nr1.evsSha) (evs2 := nr2.evsSha)
      (f₁ := ⟨nr1.mSha,nr1.sSha⟩) (f₂ := ⟨nr2.mSha,nr2.sSha⟩)
      hShaEnt1 (by rw [hsp_eq]; exact hShaEnt2)
      ⟨hShaFix1,hShaAdm1⟩ (by rw [hsp_eq]; exact ⟨hShaFix2,hShaAdm2⟩)
      (by simp [mkShaEnv,shortEnv,hLayoutEq]) (by simp [mkShaEnv,shortEnv,hLayoutEq])
      (by dsimp only [mkShaEnv,shortEnv]; rw [nr1.hsp.sp,nr2.hsp.sp,hsp_eq])
      (by dsimp only [Lantern.Reference.Sha256Short.Args.byteCount,shaArgs]
          rw [nr1.hsp.count,hsp_eq,nr2.hsp.count])
      (by rw [← hShaFix1.2.2.2.2.2.2.2.2.2.2]; exact nr1.hShaWalk)
      (by rw [← hShaFix2.2.2.2.2.2.2.2.2.2.2]; exact nr2.hShaWalk)
    rw [hnevs1,hnevs2,hLayoutEq,hsp_eq,hm,hs]

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2 hadm1 hadm2 hpub hsame hex1 hex2
  change SeedEnv at e₁ e₂
  obtain ⟨hpub, hShortOff⟩ : SamePublic e₁.toEnv e₂.toEnv ∧ e₁.shortOffset = e₂.shortOffset := hpub
  obtain ⟨s1⟩ := exec_full hent1 hadm1
  obtain ⟨s2⟩ := exec_full hent2 hadm2
  rcases hex1 with ⟨evs1, hEx1, rfl⟩
  rcases hex2 with ⟨evs2, hEx2, rfl⟩
  have hw1Eq := hadm1.1.2.2.2.2.2.2.2.2
  have hw2Eq := hadm2.1.2.2.2.2.2.2.2.2
  rw [hw1Eq] at hEx1
  rw [hw2Eq] at hEx2
  have hne1 : e₁.layout.mix ≠ e₁.layout.short :=
    fun h => (ne_of_lt hadm1.1.1.mix_lt_short) (congrArg BitVec.toNat h)
  have hne2 : e₂.layout.mix ≠ e₂.layout.short :=
    fun h => (ne_of_lt hadm2.1.1.mix_lt_short) (congrArg BitVec.toNat h)
  obtain ⟨_, hf1, hevs1⟩ := SailWalk.unique hne1 s1.walk hEx1
  obtain ⟨_, hf2, hevs2⟩ := SailWalk.unique hne2 s2.walk hEx2
  rw [← hf1, ← hevs1, ← hf2, ← hevs2]
  have hpf := pubFilter_eq hpub
  have hLayoutEq : e₁.layout = e₂.layout := by
    have hb := hpub.1
    have ht := hpub.2.1
    have he := hpub.2.2.1
    simp only [SeedEnv.layout, hb, ht, he, hShortOff]
  have hsp_eq : e₁.cpu.reg 2#5 = e₂.cpu.reg 2#5 := hpub.2.2.2.2.2.2.1
  have hpred : ∀ q : Addr,
      pubFilter e₁ q = pubFilter e₂ q := fun q => congrFun hpf q
  have hdb_congr : ∀ evs, dataBytes e₁ false evs = dataBytes e₂ false evs ∧ dataBytes e₁ true evs = dataBytes e₂ true evs := by
    intro evs; constructor <;>
    · unfold dataBytes
      change List.filter (pubFilter e₁) _ = List.filter (pubFilter e₂) _
      rw [hpf]
  obtain ⟨_, _, hStateEq, hU64Eq, hSeedMsgEq⟩ := pub_seed_mem_eq hent1 hsame
  have hstk1 : 0x80000000 + stackBoundVal ≤ (e₁.cpu.reg 2#5).toNat ∧ (e₁.cpu.reg 2#5).toNat ≤ 0x100000000 := by
    have h := hadm1.2.stackRAM; change 0x80000000 + stackBoundVal ≤ (e₁.cpu.reg 2).toNat ∧ _ at h
    simpa [show (2 : Reg) = 2#5 from rfl] using h
  have hstk2 : 0x80000000 + stackBoundVal ≤ (e₂.cpu.reg 2#5).toNat ∧ (e₂.cpu.reg 2#5).toNat ≤ 0x100000000 := by
    have h := hadm2.2.stackRAM; change 0x80000000 + stackBoundVal ≤ (e₂.cpu.reg 2).toNat ∧ _ at h
    simpa [show (2 : Reg) = 2#5 from rfl] using h
  have hC1 := pred_dataBytes_prefix e₁ hadm1.2.stackBound hstk1 hent1.2.2.2.1 a.preset
  have hC2 := pred_dataBytes_prefix e₂ hadm2.2.stackBound hstk2 hent2.2.2.2.1 a.preset
  by_cases hov : u64At m₁ a.epoch + epochsPerHistoricalVector a.preset ≥ 2 ^ 64
  · have hov2 : u64At m₂ a.epoch + epochsPerHistoricalVector a.preset ≥ 2 ^ 64 := by rw [← hU64Eq]; exact hov
    have he1 := s1.isOv hov
    have he2 := s2.isOv hov2
    rw [he1, he2, hLayoutEq, hsp_eq]
    have hPreEq := hdb_congr (prefixEvents a.preset e₂.layout.caller (e₂.cpu.reg 2#5) (addr a.epoch))
    have hOvEq := hdb_congr (ovTailEvents e₂.layout.caller (e₂.cpu.reg 2#5))
    have hO1 := pred_ovTail e₁ hadm1.2.stackBound hstk1
    have hO2 := pred_ovTail e₂ hadm2.2.stackBound hstk2
    refine ⟨?_, ?_, ?_, rfl, ?_⟩
    · dsimp only [project]; rw [dataBytes_append, dataBytes_append, hPreEq.1, hOvEq.1]
    · dsimp only [project]; rw [dataBytes_append, dataBytes_append, hPreEq.2, hOvEq.2]
    · dsimp only [project]
      have hC1' := pred_dataBytes_prefix e₁ hadm1.2.stackBound hstk1 hent1.2.2.2.1 a.preset
      have hC2' := pred_dataBytes_prefix e₂ hadm2.2.stackBound hstk2 hent2.2.2.2.1 a.preset
      rw [← hLayoutEq, ← hsp_eq] at hO2 hC2'
      rw [calls_append, calls_append]
      rw [hLayoutEq.symm, show e₂.cpu.reg 2#5 = e₁.cpu.reg 2#5 from hsp_eq.symm]
      rw [hC1.2.2.1, hO1.2.1, hC2'.2.2.1, hO2.2.1]
    · dsimp only [project]
  · have hno1 : u64At m₁ a.epoch + epochsPerHistoricalVector a.preset < 2 ^ 64 := by omega
    have hno2 : u64At m₂ a.epoch + epochsPerHistoricalVector a.preset < 2 ^ 64 := by rw [← hU64Eq]; exact hno1
    obtain ⟨nr1, hnevs1⟩ := s1.noOvNorm hno1
    obtain ⟨nr2, hnevs2⟩ := s2.noOvNorm hno2
    have hhr1 : RunEnv e₁ m₁ a := ⟨hadm1.1, hadm1.2, hent1⟩
    have hhr2 : RunEnv e₂ m₂ a := ⟨hadm2.1, hadm2.2, hent2⟩
    obtain ⟨hMixEnt1, hMixImg1, hMixAdm1⟩ := mixEnv_ready hhr1 nr1.hbPreMix nr1.hagPreMix nr1.hpm
    obtain ⟨hMixEnt2, hMixImg2, hMixAdm2⟩ := mixEnv_ready hhr2 nr2.hbPreMix nr2.hagPreMix nr2.hpm
    have hMixPub : Lantern.Proofs.RISCV64.Contract.SamePublic
        (mkMixEnv e₁ a.preset nr1.mPreMix nr1.sPreMix)
        (mkMixEnv e₂ a.preset nr2.mPreMix nr2.sPreMix) := by
      refine ⟨by simp [mkMixEnv, hLayoutEq], by cases a.preset <;> rfl, rfl, rfl,
        by dsimp only [mkMixEnv]; rw [nr1.hpm.pc, nr2.hpm.pc, hLayoutEq],
        by dsimp only [mkMixEnv]; rw [show (1 : Reg) = 1#5 from rfl, nr1.hpm.ra, nr2.hpm.ra, hLayoutEq],
        by dsimp only [mkMixEnv]; rw [show (2 : Reg) = 2#5 from rfl, nr1.hpm.sp, nr2.hpm.sp, hsp_eq],
        fun r hr => by
          dsimp only [mkMixEnv]
          simp only [lp64dArgRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · rw [show (BitVec.ofNat 5 10) = 10#5 from rfl, nr1.hpm.a0, nr2.hpm.a0]
          · rw [show (BitVec.ofNat 5 11) = 11#5 from rfl, nr1.hpm.a1, nr2.hpm.a1, hsp_eq]
          · rw [show (BitVec.ofNat 5 12) = 12#5 from rfl, nr1.hpm.a2, nr2.hpm.a2, hsp_eq]
          · rw [show (BitVec.ofNat 5 13) = 13#5 from rfl]
            have h1 := nr1.hpm.args13_17 13 (by decide); have h2 := nr2.hpm.args13_17 13 (by decide)
            change nr1.sPreMix.reg 13#5 = addr a.out at h1; change nr2.sPreMix.reg 13#5 = addr a.out at h2
            rw [h1, h2]
          · rw [show (BitVec.ofNat 5 14) = 14#5 from rfl]
            have h1 := nr1.hpm.args13_17 14 (by decide); have h2 := nr2.hpm.args13_17 14 (by decide)
            change nr1.sPreMix.reg 14#5 = e₁.cpu.reg 14#5 at h1; change nr2.sPreMix.reg 14#5 = e₂.cpu.reg 14#5 at h2
            rw [h1, h2]; exact hpub.2.2.2.2.2.2.2 14 (by decide)
          · rw [show (BitVec.ofNat 5 15) = 15#5 from rfl]
            have h1 := nr1.hpm.args13_17 15 (by decide); have h2 := nr2.hpm.args13_17 15 (by decide)
            change nr1.sPreMix.reg 15#5 = e₁.cpu.reg 15#5 at h1; change nr2.sPreMix.reg 15#5 = e₂.cpu.reg 15#5 at h2
            rw [h1, h2]; exact hpub.2.2.2.2.2.2.2 15 (by decide)
          · rw [show (BitVec.ofNat 5 16) = 16#5 from rfl]
            have h1 := nr1.hpm.args13_17 16 (by decide); have h2 := nr2.hpm.args13_17 16 (by decide)
            change nr1.sPreMix.reg 16#5 = e₁.cpu.reg 16#5 at h1; change nr2.sPreMix.reg 16#5 = e₂.cpu.reg 16#5 at h2
            rw [h1, h2]; exact hpub.2.2.2.2.2.2.2 16 (by decide)
          · rw [show (BitVec.ofNat 5 17) = 17#5 from rfl]
            have h1 := nr1.hpm.args13_17 17 (by decide); have h2 := nr2.hpm.args13_17 17 (by decide)
            change nr1.sPreMix.reg 17#5 = e₁.cpu.reg 17#5 at h1; change nr2.sPreMix.reg 17#5 = e₂.cpu.reg 17#5 at h2
            rw [h1, h2]; exact hpub.2.2.2.2.2.2.2 17 (by decide)⟩
    have hMixMemEq : ∀ p, randaoMixSpec.readable nr1.sPreMix.mem (mixArgs a (e₁.cpu.reg 2#5 - 112#64)) p →
        ¬randaoMixSpec.secret nr1.sPreMix.mem (mixArgs a (e₁.cpu.reg 2#5 - 112#64)) p →
        nr1.sPreMix.mem p = nr2.sPreMix.mem p := by
      intro p hp _
      rcases hp with hState | hEp
      · have hns1 : ¬stack e₁ p := fun hst => (hadm1.2.stackApart p hst).2.1 (statePrefixReadable (m := m₁) hent1 hState)
        have hns2 : ¬stack e₂ p := fun hst => (hadm2.2.stackApart p hst).2.1 (statePrefixReadable (m := m₂) hent2 hState)
        rw [nr1.hpm.outside p hns1, nr2.hpm.outside p hns2]
        exact hStateEq p hState
      · unfold Lantern.Reference.GetRandaoMix.readable mixArgs Within at hEp
        dsimp only at hEp
        have ⟨_, hsp1_nat1⟩ := stack_ge_bound hstk1
        have ⟨_, hsp1_nat2⟩ := stack_ge_bound hstk2
        have h48_1 : (e₁.cpu.reg 2#5 - 112#64 + 48#64).toNat = (e₁.cpu.reg 2#5).toNat - 112 + 48 :=
          stack_add_toNat hstk1 48 (by omega)
        have h48_2 : (e₂.cpu.reg 2#5 - 112#64 + 48#64).toNat = (e₂.cpu.reg 2#5).toNat - 112 + 48 :=
          stack_add_toNat hstk2 48 (by omega)
        let idx := p.toNat - (e₁.cpu.reg 2#5 - 112#64 + 48#64).toNat
        have hidx : idx < 8 := by dsimp only [idx]; omega
        have hp_eq1 : p = addr ((e₁.cpu.reg 2#5 - 112#64 + 48#64).toNat + idx) := by
          apply BitVec.eq_of_toNat_eq
          unfold addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp only [idx]; rw [h48_1]; unfold stackBoundVal at hstk1; omega)]
          dsimp only [idx]; omega
        have h48_eq : (e₁.cpu.reg 2#5 - 112#64 + 48#64).toNat = (e₂.cpu.reg 2#5 - 112#64 + 48#64).toNat := by
          rw [hsp_eq]
        have hu64_48 : u64At nr1.sPreMix.mem (e₁.cpu.reg 2#5 - 112#64 + 48#64).toNat =
            u64At nr2.sPreMix.mem (e₁.cpu.reg 2#5 - 112#64 + 48#64).toNat := by
          rw [nr1.hpm.slotEpoch, h48_eq, nr2.hpm.slotEpoch, hU64Eq]
        rw [hp_eq1]
        exact mem_eq_of_u64At_eq hu64_48 hidx
    obtain ⟨hMix_rd, hMix_wr, _, _, hMix_steps⟩ :=
      Lantern.RISCV64.lantern_get_randao_mix.publicTrace
        (mkMixEnv e₁ a.preset nr1.mPreMix nr1.sPreMix)
        (mkMixEnv e₂ a.preset nr2.mPreMix nr2.sPreMix)
        nr1.sPreMix.mem nr2.sPreMix.mem (mixArgs a (e₁.cpu.reg 2#5 - 112#64))
        ⟨nr1.mMix, nr1.sMix⟩ ⟨nr2.mMix, nr2.sMix⟩ _ _
        hMixEnt1 (by rw [hsp_eq]; exact hMixEnt2)
        ⟨hMixImg1, hMixAdm1⟩ (by rw [hsp_eq]; exact ⟨hMixImg2, hMixAdm2⟩)
        hMixPub hMixMemEq ⟨nr1.evsMix, nr1.hMixWalk, rfl⟩ ⟨nr2.evsMix, nr2.hMixWalk, rfl⟩
    dsimp only [Lantern.Proofs.RISCV64.Contract.project] at hMix_rd hMix_wr hMix_steps
    obtain ⟨hShaEnt1, hShaFix1, hShaAdm1⟩ := shaEnv_ready hhr1 nr1.hbPreSha nr1.hagPreSha nr1.hsp
    obtain ⟨hShaEnt2, hShaFix2, hShaAdm2⟩ := shaEnv_ready hhr2 nr2.hbPreSha nr2.hagPreSha nr2.hsp
    have hShaPub : Lantern.Proofs.RISCV64.Contract.SamePublic
        (mkShaEnv e₁ nr1.mPreSha nr1.sPreSha)
        (mkShaEnv e₂ nr2.mPreSha nr2.sPreSha) := by
      refine ⟨by simp [mkShaEnv, shortEnv, hLayoutEq],
        by simp [mkShaEnv, shortEnv, hLayoutEq], rfl, rfl,
        by dsimp only [mkShaEnv, shortEnv]; rw [nr1.hsp.pc, nr2.hsp.pc, hLayoutEq],
        by dsimp only [mkShaEnv, shortEnv]; rw [show (1 : Reg) = 1#5 from rfl, nr1.hsp.ra, nr2.hsp.ra, hLayoutEq],
        by dsimp only [mkShaEnv, shortEnv]; rw [show (2 : Reg) = 2#5 from rfl, nr1.hsp.sp, nr2.hsp.sp, hsp_eq],
        fun r hr => by
          dsimp only [mkShaEnv, shortEnv]
          simp only [lp64dArgRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · rw [show (BitVec.ofNat 5 10) = 10#5 from rfl, nr1.hsp.a0, nr2.hsp.a0, hsp_eq]
          · rw [show (BitVec.ofNat 5 11) = 11#5 from rfl, nr1.hsp.a1, nr2.hsp.a1, hsp_eq]
          · rw [show (BitVec.ofNat 5 12) = 12#5 from rfl, nr1.hsp.a2, nr2.hsp.a2]
          · rw [show (BitVec.ofNat 5 13) = 13#5 from rfl, nr1.hsp.a3, nr2.hsp.a3, hU64Eq]
          · rw [show (BitVec.ofNat 5 14) = 14#5 from rfl, nr1.hsp.a4, nr2.hsp.a4, hU64Eq]
          · rw [show (BitVec.ofNat 5 15) = 15#5 from rfl, nr1.hsp.a5, nr2.hsp.a5]
            exact hpub.2.2.2.2.2.2.2 15 (by decide)
          · rw [show (BitVec.ofNat 5 16) = 16#5 from rfl, nr1.hsp.a6, nr2.hsp.a6, hU64Eq]
            apply read64Mem_congr_bytes; intro j hj
            have hidx_lt : shiftedEpoch a.preset (u64At m₂ a.epoch) %
                Lantern.Reference.GetRandaoMix.epochsPerHistoricalVector a.preset <
                Lantern.Reference.GetRandaoMix.epochsPerHistoricalVector a.preset :=
              Nat.mod_lt _ (by cases a.preset <;> decide)
            have hrm_le : Lantern.Reference.GetRandaoMix.randaoMixesOffset a.preset +
                32 * Lantern.Reference.GetRandaoMix.epochsPerHistoricalVector a.preset ≤
                Lantern.Reference.GetRandaoMix.beaconStateMinBytes a.preset := by
              cases a.preset <;> decide
            have hfitS := statePrefixFits (m := m₁) hent1
            have hlt64 : a.state + Lantern.Reference.GetRandaoMix.randaoMixesOffset a.preset +
                32 * (shiftedEpoch a.preset (u64At m₂ a.epoch) % Lantern.Reference.GetRandaoMix.epochsPerHistoricalVector a.preset) + 16 + j < 2 ^ 64 := by
              unfold Fits at hfitS; omega
            rw [addr_add_nat _ j (by omega)]
            apply hStateEq
            unfold Within; rw [addr_toNat_eq hlt64]; omega
          · rw [show (BitVec.ofNat 5 17) = 17#5 from rfl, nr1.hsp.a7, nr2.hsp.a7, hU64Eq]
            apply read64Mem_congr_bytes; intro j hj
            have hidx_lt : shiftedEpoch a.preset (u64At m₂ a.epoch) %
                Lantern.Reference.GetRandaoMix.epochsPerHistoricalVector a.preset <
                Lantern.Reference.GetRandaoMix.epochsPerHistoricalVector a.preset :=
              Nat.mod_lt _ (by cases a.preset <;> decide)
            have hrm_le : Lantern.Reference.GetRandaoMix.randaoMixesOffset a.preset +
                32 * Lantern.Reference.GetRandaoMix.epochsPerHistoricalVector a.preset ≤
                Lantern.Reference.GetRandaoMix.beaconStateMinBytes a.preset := by
              cases a.preset <;> decide
            have hfitS := statePrefixFits (m := m₁) hent1
            have hlt64 : a.state + Lantern.Reference.GetRandaoMix.randaoMixesOffset a.preset +
                32 * (shiftedEpoch a.preset (u64At m₂ a.epoch) % Lantern.Reference.GetRandaoMix.epochsPerHistoricalVector a.preset) + 24 + j < 2 ^ 64 := by
              unfold Fits at hfitS; omega
            rw [addr_add_nat _ j (by omega)]
            apply hStateEq
            unfold Within; rw [addr_toNat_eq hlt64]; omega⟩
    have hShaMemEq : ∀ p, shaShortSpec.readable nr1.sPreSha.mem (shaArgs a (e₁.cpu.reg 2#5 - 112#64)) p →
        ¬shaShortSpec.secret nr1.sPreSha.mem (shaArgs a (e₁.cpu.reg 2#5 - 112#64)) p →
        nr1.sPreSha.mem p = nr2.sPreSha.mem p := by
      intro p hp _
      change Within (e₁.cpu.reg 2#5 - 112#64).toNat
          (u64At nr1.sPreSha.mem (e₁.cpu.reg 2#5 - 112#64 + 48#64).toNat) p ∨
        Within (e₁.cpu.reg 2#5 - 112#64 + 48#64).toNat 8 p at hp
      rw [nr1.hsp.count] at hp
      rcases hp with hMsg | hLen
      · unfold Within at hMsg
        let idx := p.toNat - (e₁.cpu.reg 2#5 - 112#64).toNat
        have hidx : idx < 44 := by dsimp only [idx]; omega
        have hsp1_nat1 := (stack_ge_bound hstk1).2
        have hp_eq : p = addr ((e₁.cpu.reg 2#5 - 112#64).toNat + idx) := by
          apply BitVec.eq_of_toNat_eq
          rw [addr_toNat_eq (by dsimp only [idx]; rw [hsp1_nat1]; unfold stackBoundVal at hstk1; omega)]
          dsimp only [idx]; omega
        have hbytes_eq : bytesAt nr1.sPreSha.mem (e₁.cpu.reg 2#5 - 112#64).toNat 44 =
            bytesAt nr2.sPreSha.mem (e₁.cpu.reg 2#5 - 112#64).toNat 44 := by
          rw [nr1.hsp.msg, hsp_eq, nr2.hsp.msg, hSeedMsgEq]
        rw [hp_eq]
        exact mem_eq_of_bytesAt_eq hbytes_eq hidx
      · let lenAddr := (e₁.cpu.reg 2#5 - 112#64 + 48#64).toNat
        change Within lenAddr 8 p at hLen
        unfold Within at hLen
        let idx := p.toNat - lenAddr
        have hidx : idx < 8 := by dsimp only [idx]; omega
        have hLenNat : lenAddr = (e₁.cpu.reg 2#5).toNat - 112 + 48 :=
          stack_add_toNat hstk1 48 (by decide)
        have hp_eq : p = addr (lenAddr + idx) := by
          apply BitVec.eq_of_toNat_eq
          rw [addr_toNat_eq (by rw [hLenNat]; have := hstk1.2; omega)]
          dsimp only [idx]; omega
        have hLenEq : u64At nr1.sPreSha.mem lenAddr = u64At nr2.sPreSha.mem lenAddr := by
          dsimp only [lenAddr]
          rw [nr1.hsp.count, hsp_eq, nr2.hsp.count]
        rw [hp_eq]
        exact mem_eq_of_u64At_eq hLenEq hidx
    obtain ⟨hSha_rd, hSha_wr, hSha_calls, _, hSha_steps⟩ :=
      Lantern.RISCV64.lantern_sha256_short.publicTrace
        (mkShaEnv e₁ nr1.mPreSha nr1.sPreSha)
        (mkShaEnv e₂ nr2.mPreSha nr2.sPreSha)
        nr1.sPreSha.mem nr2.sPreSha.mem (shaArgs a (e₁.cpu.reg 2#5 - 112#64))
        ⟨nr1.mSha, nr1.sSha⟩ ⟨nr2.mSha, nr2.sSha⟩ _ _
        hShaEnt1 (by rw [hsp_eq]; exact hShaEnt2)
        ⟨hShaFix1, hShaAdm1⟩ (by rw [hsp_eq]; exact ⟨hShaFix2, hShaAdm2⟩)
        hShaPub hShaMemEq ⟨nr1.evsSha, nr1.hShaWalk, rfl⟩ ⟨nr2.evsSha, nr2.hShaWalk, rfl⟩
    dsimp only [Lantern.Proofs.RISCV64.Contract.project] at hSha_rd hSha_wr hSha_calls hSha_steps
    have hMixDataEq : ∀ w, dataBytes e₁ w nr1.evsMix = dataBytes e₂ w nr2.evsMix := by
      intro w
      rw [nr1.hdataMix w, nr2.hdataMix w]
      cases w
      · rw [hMix_rd]
        change List.filter (pubFilter e₁) _ = List.filter (pubFilter e₂) _
        rw [hpf]
      · rw [hMix_wr]
        change List.filter (pubFilter e₁) _ = List.filter (pubFilter e₂) _
        rw [hpf]
    have hShaDataEq : ∀ w, dataBytes e₁ w nr1.evsSha = dataBytes e₂ w nr2.evsSha := by
      intro w
      rw [nr1.hdataSha w, nr2.hdataSha w]
      cases w
      · rw [hSha_rd]
        change List.filter (pubFilter e₁) _ = List.filter (pubFilter e₂) _
        rw [hpf]
      · rw [hSha_wr]
        change List.filter (pubFilter e₁) _ = List.filter (pubFilter e₂) _
        rw [hpf]
    have hPreEq := hdb_congr (prefixEvents a.preset e₂.layout.caller (e₂.cpu.reg 2#5) (addr a.epoch))
    have hPmEq := hdb_congr (preMixEvents e₂.layout (e₂.cpu.reg 2#5) (addr a.domain_type))
    have hCpEq := hdb_congr (copyLoopEvents e₂.layout.caller (e₂.cpu.reg 2#5 - 112#64))
    have hSsEq := hdb_congr (shaSetupEvents e₂.layout (e₂.cpu.reg 2#5 - 112#64))
    have hEpEq := hdb_congr (epilogueEvents e₂.layout.caller (e₂.cpu.reg 2#5))
    have hpm1 := pred_preMix e₁ hadm1.1.2.1 hadm1.2.stackBound hstk1 hent1.2.2.2.2.2.1
    have hpm2 := pred_preMix e₂ hadm2.1.2.1 hadm2.2.stackBound hstk2 hent2.2.2.2.2.2.1
    have hcs1 := pred_copy_shaSetup_epilogue e₁ hadm1.1.1 hadm1.1.2.1 hadm1.2.stackBound hstk1
    have hcs2 := pred_copy_shaSetup_epilogue e₂ hadm2.1.1 hadm2.1.2.1 hadm2.2.stackBound hstk2
    refine ⟨?_, ?_, ?_, rfl, ?_⟩
    · dsimp only [project]
      rw [hnevs1, hnevs2]
      simp only [dataBytes_append]
      rw [hLayoutEq, hsp_eq, hPreEq.1, hPmEq.1, hMixDataEq false,
        hCpEq.1, hSsEq.1, hShaDataEq false, hEpEq.1]
    · dsimp only [project]
      rw [hnevs1, hnevs2]
      simp only [dataBytes_append]
      rw [hLayoutEq, hsp_eq, hPreEq.2, hPmEq.2, hMixDataEq true,
        hCpEq.2, hSsEq.2, hShaDataEq true, hEpEq.2]
    · dsimp only [project]
      rw [hnevs1, hnevs2]
      simp only [calls_append]
      rw [hC1.2.2.1, hC2.2.2.1, hpm1.2.2.1, hpm2.2.2.1, nr1.hcallsMix, nr2.hcallsMix,
        hcs1.2.1, hcs2.2.1, hcs1.2.2.2.2.2.1, hcs2.2.2.2.2.2.1,
        hcs1.2.2.2.2.2.2.2.2.2.1, hcs2.2.2.2.2.2.2.2.2.2.1,
        nr1.hcallsSha, nr2.hcallsSha, hSha_calls]
    · dsimp only [project]
      rw [hnevs1, hnevs2]
      simp only [List.length_append]
      rw [hC1.2.2.2.2, hC2.2.2.2.2, hpm1.2.2.2.2, hpm2.2.2.2.2, hMix_steps,
        hcs1.2.2.2.1, hcs2.2.2.2.1, hcs1.2.2.2.2.2.2.2.1, hcs2.2.2.2.2.2.2.2.1,
        hSha_steps, hcs1.2.2.2.2.2.2.2.2.2.2.2, hcs2.2.2.2.2.2.2.2.2.2.2.2]

/-! ## Section 8: Non-Vacuity Witness -/

private def fillZeros (acc : Std.ExtHashMap Nat (BitVec 8)) (base : Nat) :
    Nat → Std.ExtHashMap Nat (BitVec 8)
  | 0 => acc
  | n + 1 => (fillZeros acc base n).insert (base + n) 0#8

private theorem fillZeros_get? (acc : Std.ExtHashMap Nat (BitVec 8)) (base n k : Nat)
    (hk : base ≤ k ∧ k < base + n) :
    (fillZeros acc base n).get? k = some 0#8 := by
  induction n with
  | zero => omega
  | succ n' ih =>
    simp only [fillZeros, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert]
    by_cases heq : base + n' = k
    · simp [heq]
    · simp [heq]; exact ih (by omega)

private def fillBytes (acc : Std.ExtHashMap Nat (BitVec 8)) (base : Nat) :
    List (BitVec 8) → Std.ExtHashMap Nat (BitVec 8)
  | [] => acc
  | b :: rest => (fillBytes acc (base + 1) rest).insert base b

private theorem fillBytes_get?_hit (acc : Std.ExtHashMap Nat (BitVec 8)) (base : Nat)
    (bs : List (BitVec 8)) (i : Nat) (hi : i < bs.length) :
    (fillBytes acc base bs).get? (base + i) = some (bs[i]'hi) := by
  induction bs generalizing base i with
  | nil => simp at hi
  | cons b rest ih =>
    cases i with
    | zero => simp [fillBytes, Std.ExtHashMap.get?_eq_getElem?]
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

private def nvBase : Addr := 0x80000000#64
private def nvSp : Addr := 0x90000000#64
private def nvRa : Addr := 0x80002000#64
private def nvSpan : Nat := 288 + lantern_sha256_short.shaImageSize
private def nvLayout : Layout := ⟨nvBase, 64, 160, nvSpan⟩

private def nvArgs : Args :=
  ⟨.minimal, 0x81000000, 0x82000000, 0x83000000, 0x84000000,
    Lantern.Reference.GetRandaoMix.beaconStateMinBytes .minimal⟩

private def nvByte (i : Nat) : BitVec 8 :=
  if i < 60 then lantern_get_randao_mix.rawByte .minimal i
  else if 64 ≤ i ∧ i < 124 then (lantern_sha256_short.patchedCallerBytes nvLayout.shortSpan)[i - 64]!
  else if 160 ≤ i ∧ i < 276 then (linkedSeedBytes nvLayout .minimal)[i - 160]!
  else if 288 ≤ i then Crypto.RISCV64.image[i - 288]!.toBitVec
  else 0#8

private def nvImage : List (BitVec 8) := List.ofFn (fun i : Fin nvSpan => nvByte i.val)

private theorem nvImage_length : nvImage.length = nvSpan := List.length_ofFn

private def nvMem : Lantern.Reference.Memory := fun p =>
  if 0x80000000 ≤ p.toNat ∧ p.toNat < 0x80000000 + nvSpan then
    nvByte (p.toNat - 0x80000000)
  else 0#8

private def nvSailMem : Std.ExtHashMap Nat (BitVec 8) :=
  fillBytes (fillZeros ∅ 0x80000000 0x80000000) 0x80000000 nvImage

private def nvCpu : CPU :=
  { pc := nvLayout.caller
    regs := fun r =>
      if r = 1#5 then nvRa
      else if r = 2#5 then nvSp
      else if r = 10#5 then BitVec.ofNat 64 nvArgs.state
      else if r = 11#5 then BitVec.ofNat 64 nvArgs.epoch
      else if r = 12#5 then BitVec.ofNat 64 nvArgs.domain_type
      else if r = 13#5 then BitVec.ofNat 64 nvArgs.out
      else 0#64
    mem := nvMem }

private def nvSail : SailMachine :=
  scalarStateInit nvCpu.pc nvCpu.reg nvSailMem

private theorem nvSail_board : ScalarBoard nvSail :=
  scalarStateInit_board nvCpu.pc nvCpu.reg nvSailMem

set_option maxRecDepth 8192 in
private theorem nvSail_view : StateAgrees ramWindowPred nvSail nvCpu := by
  refine ⟨scalarStateInit_regsAgree nvCpu nvSailMem, ?_⟩
  intro p hp
  unfold ramWindowPred at hp; rw [decide_eq_true_eq] at hp
  change nvSailMem.get? p.toNat = some (nvMem p)
  dsimp only [nvSailMem]
  by_cases hk : 0x80000000 ≤ p.toNat ∧ p.toNat < 0x80000000 + nvSpan
  · have hlen : p.toNat - 0x80000000 < nvImage.length := by rw [nvImage_length]; omega
    have hhit := fillBytes_get?_hit (fillZeros ∅ 0x80000000 0x80000000) 0x80000000
      nvImage (p.toNat - 0x80000000) hlen
    rw [show 0x80000000 + (p.toNat - 0x80000000) = p.toNat by omega] at hhit
    rw [hhit]
    simp [nvMem, hk, nvImage]
  · have hmiss := fillBytes_get?_miss (fillZeros ∅ 0x80000000 0x80000000) 0x80000000
      nvImage p.toNat (by rw [nvImage_length]; have := hp.1; omega)
    rw [hmiss, fillZeros_get? ∅ 0x80000000 0x80000000 p.toNat ⟨hp.1, by have := hp.2; omega⟩]
    simp [nvMem, hk]

private theorem nvMem_byte (i : Nat) (hi : i < nvSpan) :
    nvMem (nvBase + BitVec.ofNat 64 i) = nvByte i := by
  have hi' : i < 1632 := hi
  have haddr : (nvBase + BitVec.ofNat 64 i).toNat = 0x80000000 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show nvBase.toNat = 0x80000000 from rfl,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hcond : 0x80000000 ≤ 0x80000000 + i ∧ 0x80000000 + i < 0x80000000 + nvSpan := by omega
  rw [nvMem, haddr, ite_eq_left hcond, Nat.add_sub_cancel_left]

private theorem nvMem_codeLoaded : CodeLoaded .minimal nvLayout nvMem := by
  refine ⟨?_, ⟨by decide, by decide, ?_⟩, ⟨by decide, ?_, ?_⟩⟩
  · intro i hi
    change i < 116 at hi
    change nvMem (nvBase + BitVec.ofNat 64 160 + BitVec.ofNat 64 i) = _
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, nvMem_byte _ (by change 160 + i < 1632; omega)]
    simp only [nvByte, show ¬ 160 + i < 60 by omega, show ¬ (64 ≤ 160 + i ∧ 160 + i < 124) by omega,
      ite_eq_left (show 160 ≤ 160 + i ∧ 160 + i < 276 by omega), ↓reduceIte, Nat.add_sub_cancel_left]
  · intro i hi
    have h60 : lantern_get_randao_mix.presetTextBytes .minimal ≤ 60 := by decide
    change nvMem (nvBase + BitVec.ofNat 64 i) = _
    rw [nvMem_byte i (by change i < 1632; omega), nvByte, ite_eq_left (by omega : i < 60)]
  · intro i hi
    change i < 60 at hi
    change nvMem (nvBase + BitVec.ofNat 64 64 + BitVec.ofNat 64 i) = _
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, nvMem_byte _ (by change 64 + i < 1632; omega)]
    simp only [nvByte, show ¬ 64 + i < 60 by omega, ite_eq_left (show 64 ≤ 64 + i ∧ 64 + i < 124 by omega),
      ↓reduceIte, Nat.add_sub_cancel_left]
  · intro i hi
    change i < 1344 at hi
    change nvMem (nvBase + BitVec.ofNat 64 64 + BitVec.ofNat 64 (224 + i)) = _
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 64 + (224 + i) = 288 + i by omega,
      nvMem_byte _ (by change 288 + i < 1632; omega)]
    simp only [nvByte, show ¬ 288 + i < 60 by omega, show ¬ (64 ≤ 288 + i ∧ 288 + i < 124) by omega,
      show ¬ (160 ≤ 288 + i ∧ 288 + i < 276) by omega, show 288 ≤ 288 + i by omega,
      ↓reduceIte, Nat.add_sub_cancel_left]

private def nvEnv : SeedEnv :=
  { sail := nvSail
    cpu := nvCpu
    base := nvBase
    textBytes := nvSpan
    entryOffset := 160
    shortOffset := 64
    bound := stackBoundVal
    calleeName := fun a =>
      if a == nvLayout.mix then "lantern_get_randao_mix"
      else if a == nvLayout.short then "lantern_sha256_short"
      else if a == nvLayout.crypto then "crypto_sha256"
      else ""
    view := StateAgrees ramWindowPred nvSail nvCpu
    board := ScalarBoard nvSail
    placed := RAMWindow nvBase nvSpan
    imageRead := CodeLoaded .minimal nvLayout nvCpu.mem
    canRead := ramWindowPred
    canWrite := ramWindowPred
    execRun := SailWalk nvLayout }

private theorem nvEnv_fix : fixEnv nvEnv .minimal :=
  ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem nvEntry : spec.entry nvMem nvArgs := by
  unfold spec GetSeed.spec entry Fits Apart nvArgs
  decide

private theorem nvAdm : machine.admissible nvEnv nvMem nvArgs := by
  refine ⟨nvEnv_fix, ?_⟩
  have hplaced : RAMWindow nvBase nvSpan := by
    unfold RAMWindow nvBase nvSpan; decide
  refine
    { board := nvSail_board
      view := nvSail_view
      placed := hplaced
      imageRead := nvMem_codeLoaded
      memory := fun _ => rfl
      pc := rfl
      argCount := by decide
      argRegs := fun i hi => by
        have hi4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
          change i < [nvArgs.state, nvArgs.epoch, nvArgs.domain_type, nvArgs.out].length at hi
          simp only [List.length_cons, List.length_nil] at hi; omega
        rcases hi4 with rfl | rfl | rfl | rfl <;> rfl
      argFit := fun x hx => by
        simp only [argsList, GetSeed.argsList, nvArgs,
          List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> decide
      spAligned := by decide
      stackBound := rfl
      stackRAM := by decide
      raEven := by decide
      stackApart := fun p hp => by
        have hsp_nat : (nvEnv.cpu.reg 2).toNat = 0x90000000 := rfl
        have hb_nat : nvEnv.base.toNat = 0x80000000 := rfl
        have htb : nvEnv.textBytes = 1632 := rfl
        have hbd : nvEnv.bound = 736 := rfl
        unfold stack at hp
        rw [hbd, hsp_nat] at hp
        refine ⟨?_, ?_, ?_⟩
        · unfold image Within; rw [hb_nat, htb]; omega
        · unfold spec GetSeed.spec readable nvArgs Within; simp only [Lantern.Reference.GetRandaoMix.beaconStateMinBytes]; omega
        · unfold spec GetSeed.spec writable nvArgs Within; simp only; omega
      dataApart := fun p hp => by
        have hb_nat : nvEnv.base.toNat = 0x80000000 := rfl
        have htb : nvEnv.textBytes = 1632 := rfl
        unfold spec GetSeed.spec writable nvArgs Within at hp
        simp only at hp
        unfold image Within; rw [hb_nat, htb]; omega
      stackPerm := fun p hp => by
        have hsp_nat : (nvEnv.cpu.reg 2).toNat = 0x90000000 := rfl
        have hbd : nvEnv.bound = 736 := rfl
        unfold stack at hp
        rw [hbd, hsp_nat] at hp
        have hw : RAMWindow p 1 := ⟨by omega, by omega⟩
        have hcw : ramWindowPred p 1 = true := by unfold ramWindowPred; rw [decide_eq_true_eq]; exact hw
        exact ⟨hcw, hcw⟩
      readPerm := fun p hp => by
        unfold spec GetSeed.spec readable nvArgs Within at hp
        simp only [Lantern.Reference.GetRandaoMix.beaconStateMinBytes] at hp
        have hw : RAMWindow p 1 := by rcases hp with h | h | h <;> exact ⟨by omega, by omega⟩
        change ramWindowPred p 1 = true
        unfold ramWindowPred; rw [decide_eq_true_eq]; exact hw
      writePerm := fun p hp => by
        unfold spec GetSeed.spec writable nvArgs Within at hp
        simp only at hp
        have hw : RAMWindow p 1 := ⟨by omega, by omega⟩
        have hcw : ramWindowPred p 1 = true := by unfold ramWindowPred; rw [decide_eq_true_eq]; exact hw
        exact ⟨hcw, hcw⟩ }

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a :=
  ⟨nvEnv, nvMem, nvArgs, nvEntry, nvAdm⟩

end Lantern.RISCV64.lantern_get_seed

end
