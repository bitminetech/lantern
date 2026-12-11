import LanternReference.IncreaseBalance
import LanternModels.RISCV64
import LanternModels.RISCV64.lantern_increase_balanceImage
import LanternProofs.RISCV64.Contract
import LanternProofs.RISCV64.Helpers
import LanternProofs.RISCV64.SailDataHelpers

/-!
RISC-V (`RV64GC`, LP64D) formal verification (`equal`, `publicTrace`, `nonVacuity`) for
`lantern_increase_balance` (`fork` object, 52/48 bytes, presets `mainnet` and `minimal`,
all 8 forks `phase0`..`gloas`, `linux-riscv64`).
-/
noncomputable section

namespace Lantern.RISCV64.lantern_increase_balance

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models
open Lantern.Models.RISCV64
open Lantern.Models.RISCV64.lantern_increase_balance
open Lantern.Reference
open Lantern.Reference.IncreaseBalance
open Lantern.Contract
open Lantern.Proofs.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem

abbrev spec := Lantern.Reference.IncreaseBalance.spec
abbrev argsList := Lantern.Reference.IncreaseBalance.argsList

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 18

/-! ## Preset Code Images & Concrete Decodes -/

def presetRawBytes : Preset → ByteArray
  | .mainnet => bytes0
  | .minimal => bytes1

def presetTextBytes : Preset → Nat
  | .mainnet => 52
  | .minimal => 48

def tailOff : Preset → Nat
  | .mainnet => 32
  | .minimal => 28

def rawByte (p : Preset) (i : Nat) : BitVec 8 :=
  BitVec.ofNat 8 (presetRawBytes p)[i]!.toNat

private abbrev rawHalf (p : Preset) (off : Nat) : BitVec 16 :=
  (rawByte p (off + 1)).append (rawByte p off)

private abbrev rawWord (p : Preset) (off : Nat) : BitVec 32 :=
  (((rawByte p (off + 3)).append (rawByte p (off + 2))).append
    (rawByte p (off + 1))).append (rawByte p off)

private theorem th_00 (p : Preset) : rawHalf p 0 = 0x6194#16 := by cases p <;> decide
private theorem th_02 (p : Preset) : rawHalf p 2 = 0x6218#16 := by cases p <;> decide

private theorem mw_04 : rawWord .mainnet 4  = 0x000808b7#32 := by decide
private theorem mw_08 : rawWord .mainnet 8  = 0x14088893#32 := by decide
private theorem mh_12 : rawHalf .mainnet 12 = 0x98aa#16     := by decide
private theorem mw_14 : rawWord .mainnet 14 = 0x0008b803#32 := by decide
private theorem mw_18 : rawWord .mainnet 18 = 0x000808b7#32 := by decide
private theorem mw_22 : rawWord .mainnet 22 = 0x13888893#32 := by decide
private theorem mh_26 : rawHalf .mainnet 26 = 0x98aa#16     := by decide
private theorem mw_28 : rawWord .mainnet 28 = 0x0008b783#32 := by decide

private theorem nh_04 : rawHalf .minimal 4  = 0x6885#16     := by decide
private theorem nw_06 : rawWord .minimal 6  = 0x14088893#32 := by decide
private theorem nh_10 : rawHalf .minimal 10 = 0x98aa#16     := by decide
private theorem nw_12 : rawWord .minimal 12 = 0x0008b803#32 := by decide
private theorem nh_16 : rawHalf .minimal 16 = 0x6885#16     := by decide
private theorem nw_18 : rawWord .minimal 18 = 0x13888893#32 := by decide
private theorem nh_22 : rawHalf .minimal 22 = 0x98aa#16     := by decide
private theorem nw_24 : rawWord .minimal 24 = 0x0008b783#32 := by decide

private theorem th_t00 (p : Preset) : rawHalf p (tailOff p + 0)  = 0x97aa#16     := by cases p <;> decide
private theorem th_t02 (p : Preset) : rawHalf p (tailOff p + 2)  = 0x068e#16     := by cases p <;> decide
private theorem th_t04 (p : Preset) : rawHalf p (tailOff p + 4)  = 0x97b6#16     := by cases p <;> decide
private theorem tw_t06 (p : Preset) : rawWord p (tailOff p + 6)  = 0x0007b803#32 := by cases p <;> decide
private theorem th_t10 (p : Preset) : rawHalf p (tailOff p + 10) = 0x983a#16     := by cases p <;> decide
private theorem tw_t12 (p : Preset) : rawWord p (tailOff p + 12) = 0x0107b023#32 := by cases p <;> decide
private theorem th_t16 (p : Preset) : rawHalf p (tailOff p + 16) = 0x4501#16     := by cases p <;> decide
private theorem th_t18 (p : Preset) : rawHalf p (tailOff p + 18) = 0x8082#16     := by cases p <;> decide

private abbrev iCldIdx  : instruction := .Make_instruction_C (.C_LD (0#5, .Cregidx 3#3, .Cregidx 5#3))
private abbrev iCldDlt  : instruction := .Make_instruction_C (.C_LD (0#5, .Cregidx 4#3, .Cregidx 6#3))

private abbrev imLui80  : instruction := .Make_instruction_U (.UTYPE (0x00080#20, .Regidx 17#5, .LUI))
private abbrev inClui1  : instruction := .Make_instruction_C (.C_LUI (1#6, .Regidx 17#5))
private abbrev iAddi140 : instruction := .Make_instruction_I (.ITYPE (0x140#12, .Regidx 17#5, .Regidx 17#5, .ADDI))
private abbrev iAddi138 : instruction := .Make_instruction_I (.ITYPE (0x138#12, .Regidx 17#5, .Regidx 17#5, .ADDI))
private abbrev iCaddA7  : instruction := .Make_instruction_C (.C_ADD (.Regidx 17#5, .Regidx 10#5))
private abbrev iLdCnt   : instruction := .Make_instruction_L (.LOAD (0#12, .Regidx 17#5, .Regidx 16#5, false, 8))
private abbrev iLdOff   : instruction := .Make_instruction_L (.LOAD (0#12, .Regidx 17#5, .Regidx 15#5, false, 8))

private abbrev it0 : instruction := .Make_instruction_C (.C_ADD (.Regidx 15#5, .Regidx 10#5))
private abbrev it1 : instruction := .Make_instruction_C (.C_SLLI (3#6, .Regidx 13#5))
private abbrev it2 : instruction := .Make_instruction_C (.C_ADD (.Regidx 15#5, .Regidx 13#5))
private abbrev it3 : instruction := .Make_instruction_L (.LOAD (0#12, .Regidx 15#5, .Regidx 16#5, false, 8))
private abbrev it4 : instruction := .Make_instruction_C (.C_ADD (.Regidx 16#5, .Regidx 14#5))
private abbrev it5 : instruction := .Make_instruction_S (.STORE (0#12, .Regidx 16#5, .Regidx 15#5, 8))
private abbrev it6 : instruction := .Make_instruction_C (.C_LI (0#6, .Regidx 10#5))
private abbrev it7 : instruction := .Make_instruction_C (.C_JR (.Regidx 1#5))

private theorem dec_CldIdx (m : SailMachine) (hb : BareMachine m) :
    (ext_decode_compressed 0x6194#16).run m = .ok iCldIdx m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m hb]

private theorem dec_CldDlt (m : SailMachine) (hb : BareMachine m) :
    (ext_decode_compressed 0x6218#16).run m = .ok iCldDlt m := by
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
private theorem dec_iAddi140 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode 0x14088893#32).run m = .ok iAddi140 m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_iAddi138 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode 0x13888893#32).run m = .ok iAddi138 m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_CaddA7 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode_compressed 0x98aa#16).run m = .ok iCaddA7 m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [bne_regidx, run_andM, run_encdec_reg_ok, zreg,
    zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, run_zca_ok m hb,
    Sail.BitVec.extractLsb, BitVec.extractLsb]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_LdCnt (m : SailMachine) (hb : BareMachine m) :
    (ext_decode 0x0008b803#32).run m = .ok iLdCnt m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_LdOff (m : SailMachine) (hb : BareMachine m) :
    (ext_decode 0x0008b783#32).run m = .ok iLdOff m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_it0 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode_compressed 0x97aa#16).run m = .ok it0 m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [bne_regidx, run_andM, run_encdec_reg_ok, zreg,
    zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, run_zca_ok m hb,
    Sail.BitVec.extractLsb, BitVec.extractLsb]

private theorem dec_it1 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode_compressed 0x068e#16).run m = .ok it1 m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m hb]

private theorem dec_it2 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode_compressed 0x97b6#16).run m = .ok it2 m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [bne_regidx, run_andM, run_encdec_reg_ok, zreg,
    zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, run_zca_ok m hb,
    Sail.BitVec.extractLsb, BitVec.extractLsb]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_it3 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode 0x0007b803#32).run m = .ok it3 m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_it4 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode_compressed 0x983a#16).run m = .ok it4 m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [bne_regidx, run_andM, run_encdec_reg_ok, zreg,
    zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, run_zca_ok m hb,
    Sail.BitVec.extractLsb, BitVec.extractLsb]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_it5 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode 0x0107b023#32).run m = .ok it5 m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_it6 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode_compressed 0x4501#16).run m = .ok it6 m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok,
    Functions.xlen, run_zca_ok m hb, Sail.BitVec.extractLsb, BitVec.extractLsb]

private theorem dec_it7 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode_compressed 0x8082#16).run m = .ok it7 m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg,
    zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb,
    BitVec.extractLsb, run_zca_ok m hb]

/-! ## Symbolic Transitions & `GenericSailWalk` -/

def CodePlaced (p : Preset) (base : Addr) (mem : Lantern.Reference.Memory) : Prop :=
  RAMWindow base (presetTextBytes p) ∧ base.toNat % 4 = 0 ∧
  ∀ i < presetTextBytes p, mem (base + BitVec.ofNat 64 i) = rawByte p i

def instRet : instruction → Bool
  | .Make_instruction_C (.C_JR (.Regidx 1#5)) => true
  | _ => false

def dataAccessesAt (s : CPU) : instruction → List DataAccess
  | .Make_instruction_C (.C_LD (0#5, .Cregidx 3#3, .Cregidx 5#3)) =>
      [⟨false, s.reg 11#5, 8⟩]
  | .Make_instruction_C (.C_LD (0#5, .Cregidx 4#3, .Cregidx 6#3)) =>
      [⟨false, s.reg 12#5, 8⟩]
  | .Make_instruction_L (.LOAD (0#12, .Regidx 17#5, .Regidx 16#5, false, 8)) =>
      [⟨false, s.reg 17#5, 8⟩]
  | .Make_instruction_L (.LOAD (0#12, .Regidx 17#5, .Regidx 15#5, false, 8)) =>
      [⟨false, s.reg 17#5, 8⟩]
  | .Make_instruction_L (.LOAD (0#12, .Regidx 15#5, .Regidx 16#5, false, 8)) =>
      [⟨false, s.reg 15#5, 8⟩]
  | .Make_instruction_S (.STORE (0#12, .Regidx 16#5, .Regidx 15#5, 8)) =>
      [⟨true, s.reg 15#5, 8⟩]
  | _ => []

def cpuStep (s : CPU) : instruction → CPU
  | .Make_instruction_C (.C_LD (0#5, .Cregidx 3#3, .Cregidx 5#3)) =>
      cpuPut (cpuAdvance s 2) 13#5 (read64Mem s.mem (s.reg 11#5))
  | .Make_instruction_C (.C_LD (0#5, .Cregidx 4#3, .Cregidx 6#3)) =>
      cpuPut (cpuAdvance s 2) 14#5 (read64Mem s.mem (s.reg 12#5))
  | .Make_instruction_U (.UTYPE (0x00080#20, .Regidx 17#5, .LUI)) =>
      cpuPut (cpuAdvance s 4) 17#5 0x80000#64
  | .Make_instruction_C (.C_LUI (1#6, .Regidx 17#5)) =>
      cpuPut (cpuAdvance s 2) 17#5 0x1000#64
  | .Make_instruction_I (.ITYPE (0x140#12, .Regidx 17#5, .Regidx 17#5, .ADDI)) =>
      cpuPut (cpuAdvance s 4) 17#5 (s.reg 17#5 + 0x140#64)
  | .Make_instruction_I (.ITYPE (0x138#12, .Regidx 17#5, .Regidx 17#5, .ADDI)) =>
      cpuPut (cpuAdvance s 4) 17#5 (s.reg 17#5 + 0x138#64)
  | .Make_instruction_C (.C_ADD (.Regidx 17#5, .Regidx 10#5)) =>
      cpuPut (cpuAdvance s 2) 17#5 (s.reg 17#5 + s.reg 10#5)
  | .Make_instruction_L (.LOAD (0#12, .Regidx 17#5, .Regidx 16#5, false, 8)) =>
      cpuPut (cpuAdvance s 4) 16#5 (read64Mem s.mem (s.reg 17#5))
  | .Make_instruction_L (.LOAD (0#12, .Regidx 17#5, .Regidx 15#5, false, 8)) =>
      cpuPut (cpuAdvance s 4) 15#5 (read64Mem s.mem (s.reg 17#5))
  | .Make_instruction_C (.C_ADD (.Regidx 15#5, .Regidx 10#5)) =>
      cpuPut (cpuAdvance s 2) 15#5 (s.reg 15#5 + s.reg 10#5)
  | .Make_instruction_C (.C_SLLI (3#6, .Regidx 13#5)) =>
      cpuPut (cpuAdvance s 2) 13#5 (s.reg 13#5 <<< 3)
  | .Make_instruction_C (.C_ADD (.Regidx 15#5, .Regidx 13#5)) =>
      cpuPut (cpuAdvance s 2) 15#5 (s.reg 15#5 + s.reg 13#5)
  | .Make_instruction_L (.LOAD (0#12, .Regidx 15#5, .Regidx 16#5, false, 8)) =>
      cpuPut (cpuAdvance s 4) 16#5 (read64Mem s.mem (s.reg 15#5))
  | .Make_instruction_C (.C_ADD (.Regidx 16#5, .Regidx 14#5)) =>
      cpuPut (cpuAdvance s 2) 16#5 (s.reg 16#5 + s.reg 14#5)
  | .Make_instruction_S (.STORE (0#12, .Regidx 16#5, .Regidx 15#5, 8)) =>
      { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg 15#5) (s.reg 16#5) }
  | .Make_instruction_C (.C_LI (0#6, .Regidx 10#5)) =>
      cpuPut (cpuAdvance s 2) 10#5 0#64
  | .Make_instruction_C (.C_JR (.Regidx 1#5)) =>
      { cpuAdvance s 2 with pc := s.reg 1#5 &&& ~~~(1 : Addr) }
  | _ => s

private theorem cpuStep_iCldIdx (s : CPU) : cpuStep s iCldIdx = cpuPut (cpuAdvance s 2) 13#5 (read64Mem s.mem (s.reg 11#5)) := rfl
private theorem cpuStep_iCldDlt (s : CPU) : cpuStep s iCldDlt = cpuPut (cpuAdvance s 2) 14#5 (read64Mem s.mem (s.reg 12#5)) := rfl
private theorem cpuStep_imLui80 (s : CPU) : cpuStep s imLui80 = cpuPut (cpuAdvance s 4) 17#5 0x80000#64 := rfl
private theorem cpuStep_inClui1 (s : CPU) : cpuStep s inClui1 = cpuPut (cpuAdvance s 2) 17#5 0x1000#64 := rfl
private theorem cpuStep_iAddi140 (s : CPU) : cpuStep s iAddi140 = cpuPut (cpuAdvance s 4) 17#5 (s.reg 17#5 + 0x140#64) := rfl
private theorem cpuStep_iAddi138 (s : CPU) : cpuStep s iAddi138 = cpuPut (cpuAdvance s 4) 17#5 (s.reg 17#5 + 0x138#64) := rfl
private theorem cpuStep_iCaddA7 (s : CPU) : cpuStep s iCaddA7 = cpuPut (cpuAdvance s 2) 17#5 (s.reg 17#5 + s.reg 10#5) := rfl
private theorem cpuStep_iLdCnt (s : CPU) : cpuStep s iLdCnt = cpuPut (cpuAdvance s 4) 16#5 (read64Mem s.mem (s.reg 17#5)) := rfl
private theorem cpuStep_iLdOff (s : CPU) : cpuStep s iLdOff = cpuPut (cpuAdvance s 4) 15#5 (read64Mem s.mem (s.reg 17#5)) := rfl
private theorem cpuStep_it0 (s : CPU) : cpuStep s it0 = cpuPut (cpuAdvance s 2) 15#5 (s.reg 15#5 + s.reg 10#5) := rfl
private theorem cpuStep_it1 (s : CPU) : cpuStep s it1 = cpuPut (cpuAdvance s 2) 13#5 (s.reg 13#5 <<< 3) := rfl
private theorem cpuStep_it2 (s : CPU) : cpuStep s it2 = cpuPut (cpuAdvance s 2) 15#5 (s.reg 15#5 + s.reg 13#5) := rfl
private theorem cpuStep_it3 (s : CPU) : cpuStep s it3 = cpuPut (cpuAdvance s 4) 16#5 (read64Mem s.mem (s.reg 15#5)) := rfl
private theorem cpuStep_it4 (s : CPU) : cpuStep s it4 = cpuPut (cpuAdvance s 2) 16#5 (s.reg 16#5 + s.reg 14#5) := rfl
private theorem cpuStep_it5 (s : CPU) : cpuStep s it5 = { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg 15#5) (s.reg 16#5) } := rfl
private theorem cpuStep_it6 (s : CPU) : cpuStep s it6 = cpuPut (cpuAdvance s 2) 10#5 0#64 := rfl
private theorem cpuStep_it7 (s : CPU) : cpuStep s it7 = { cpuAdvance s 2 with pc := s.reg 1#5 &&& ~~~(1 : Addr) } := rfl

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
  e.imageRead = (∀ q, Within e.base.toNat (presetTextBytes p) q → e.canRead q 1 = true) ∧
  e.execRun = SailWalk e.canRead

def machine : Lantern.Contract.Machine Args :=
  let base := Lantern.Proofs.RISCV64.Contract.machine spec argsList (fun _ => False)
  { base with
    admissible := fun e m a =>
      HasImage e a.preset ∧
      Admissible (argsList a) (spec.stackBound .riscv64 m a)
        (spec.readable m a) (spec.writable m a) e m }

/-! ## Address, Memory, Fetch, and BitVec Helpers -/

private theorem u64At_eq_of_agree (m₁ m₂ : Lantern.Reference.Memory) (b : Nat)
    (h : ∀ j < 8, m₁ (addr (b + j)) = m₂ (addr (b + j))) :
    u64At m₁ b = u64At m₂ b := by
  have hle : ∀ n ≤ 8, ∀ off, (∀ j < n, m₁ (addr (b + off + j)) = m₂ (addr (b + off + j))) →
      readLE m₁ (b + off) n = readLE m₂ (b + off) n := by
    intro n
    induction n with
    | zero => intro _ _ _; rfl
    | succ n ih =>
      intro hn off hsub
      have h0 := hsub 0 (by omega)
      simp only [Nat.add_zero] at h0
      have hrest := ih (by omega) (off + 1) (fun j hj => by
        have hsub' := hsub (j + 1) (by omega)
        rwa [show b + (off + 1) + j = b + off + (j + 1) from by omega])
      simp only [readLE, byteAt, h0]
      rw [show b + off + 1 = b + (off + 1) from by omega, hrest]
  exact hle 8 (Nat.le_refl 8) 0 (by simpa using h)

private theorem within_of_add {a n j : Nat} (hfit : Fits a n) (hj : j < n) :
    Within a n (addr a + BitVec.ofNat 64 j) := by
  rw [addr_add_nat a j (by unfold Fits at hfit; omega)]
  have hlt : a + j < 2 ^ 64 := by unfold Fits at hfit; omega
  unfold Within
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  omega

private theorem within_of_le_add {a n b k : Nat} (_hle : a ≤ b) (_hadd : b + k ≤ a + n)
    (hfit : Fits a n) {j : Nat} (hj : j < k) :
    Within a n (addr b + BitVec.ofNat 64 j) := by
  have hlt : b + j < 2 ^ 64 := by unfold Fits at hfit; omega
  rw [addr_add_nat b j hlt]
  unfold Within
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  omega

private theorem balancesOffset_fits (p : Preset) :
    balancesOffset p + 16 ≤ beaconStateMinBytes p := by
  cases p <;> decide

private theorem balancesOffset_mod8 (p : Preset) :
    balancesOffset p % 8 = 0 := by
  cases p <;> decide

private theorem target_fits {m : Lantern.Reference.Memory} {a : Args} (hent : spec.entry m a) :
    Fits (targetBalanceAddr m a) 8 := by
  rcases hent with ⟨_, _, _, _, hfit_bal, _, _, hidx, _⟩
  unfold Fits targetBalanceAddr balanceAddr at *
  omega

private theorem target_apart_fixed {m : Lantern.Reference.Memory} {a : Args} (hent : spec.entry m a)
    {p : Lantern.Reference.Address} (hw : Within (targetBalanceAddr m a) 8 p) :
    ¬Within a.state (beaconStateMinBytes a.preset) p := by
  rcases hent with ⟨_, _, _, hle, _, _, _, hidx, _⟩
  unfold Within targetBalanceAddr balanceAddr at *
  omega

private theorem target_apart_other_balance {m : Lantern.Reference.Memory} {a : Args}
    (hent : spec.entry m a) {i : Nat} (hne : i ≠ u64At m a.index)
    {p : Lantern.Reference.Address} (hw : Within (balanceAddr m a i) 8 p) :
    ¬Within (targetBalanceAddr m a) 8 p := by
  rcases hent with ⟨_, _, _, _, _, _, _, hidx, _⟩
  unfold Within targetBalanceAddr balanceAddr at *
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

private theorem code_canReadSpan {canRead : Addr → Nat → Bool} {base : Addr} {textBytes : Nat}
    (him : ∀ q, Within base.toNat textBytes q → canRead q 1 = true)
    (hwin : RAMWindow base textBytes) {off n : Nat} (hle : off + n ≤ textBytes) :
    canReadSpan canRead (base + BitVec.ofNat 64 off) n = true := by
  refine canReadSpan_of_all _ n fun j hj => him _ ?_
  have hno := hwin.noWrap
  have hadd : base + BitVec.ofNat 64 off + BitVec.ofNat 64 j = BitVec.ofNat 64 (base.toNat + off + j) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + off < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + off + j < 2 ^ 64)]
  rw [hadd]
  unfold Within
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem pc_mod2_zero {p : Preset} {base : Addr} (hal : base.toNat % 4 = 0)
    {off : Nat} (heven : off % 2 = 0)
    (hwin : RAMWindow base (presetTextBytes p)) (hoff : off < presetTextBytes p) :
    (base + BitVec.ofNat 64 off).toNat % 2 = 0 := by
  have hno := hwin.noWrap
  have hoff64 : off < 2 ^ 64 := by omega
  have hsum : base.toNat + off < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoff64, Nat.mod_eq_of_lt hsum]
  omega

private theorem pc_align4_false {p : Preset} {base : Addr} (_hal : base.toNat % 4 = 0)
    {off : Nat} (hmod : off % 4 = 2)
    (hwin : RAMWindow base (presetTextBytes p)) (hoff : off < presetTextBytes p) :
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

/-! ## Generic Opaque Per-Instruction Step Lemmas -/

private theorem step_c_ld {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (offPC : Nat) (hoffPC : offPC + 2 ≤ presetTextBytes p) (hmod : offPC % 2 = 0)
    (half : BitVec 16) (hh : rawHalf p offPC = half) (hrvc : isRVC half = true)
    (srcC dstC : cregidx) (srcReg dstReg : Reg)
    (hsrc_eq : creg2reg_idx srcC = .Regidx srcReg)
    (hdst_eq : creg2reg_idx dstC = .Regidx dstReg)
    (targetNat : Nat) (inst : instruction)
    (hinst : inst = .Make_instruction_C (.C_LD (0#5, srcC, dstC)))
    (hdec : (ext_decode_compressed half).run m = .ok inst m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (presetTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 offPC)
    (hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → offPC + 4 ≤ presetTextBytes p)
    (hs_src : s.reg srcReg = addr targetNat)
    (hfit_t : Fits targetNat 8) (hal_t : targetNat % 8 = 0)
    (hwin_t : RAMWindow (addr targetNat) 8)
    (hspan_t : canReadSpan canRead (addr targetNat) 8 = true) :
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuPut (cpuAdvance s 2) dstReg (read64Mem s.mem (s.reg srcReg))) := by
  have hread2 : readValue s.mem s.pc 2 = half := by
    rw [hpc]; exact (code_readValue_2 hpl hoffPC).trans hh
  have hwin2 : RAMWindow s.pc 2 := hpc ▸ hpl.1.offset hoffPC
  have hwin4' : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun hal =>
    hpc ▸ hpl.1.offset (hwin4 hal)
  have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 hmod hpl.1 (by omega)
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 hoffPC
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun hal =>
    hpc ▸ code_canReadSpan him hpl.1 (hwin4 hal)
  let exp : instruction := .Make_instruction_L (.LOAD (0#12, .Regidx srcReg, .Regidx dstReg, false, 8))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported inst).run next = .ok (.ExecuteAs exp) next := by
    subst hinst
    simp only [executeSupported, executeScalar, hsrc_eq, hdst_eq, exp]
    have hz : (zero_extend (0#5 +++ 0#3 : BitVec 8) : BitVec 12) = 0#12 := by decide
    rw [hz]; rfl
  have hadd : s.reg srcReg + (0#12 : BitVec 12).signExtend 64 = s.reg srcReg := by
    rw [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
  have hea : s.reg srcReg + (0#12 : BitVec 12).signExtend 64 = addr targetNat := by rw [hadd, hs_src]
  have hal_a : (s.reg srcReg + (0#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [hea]
    simp [addr, Lantern.Reference.addr, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by unfold Fits at hfit_t; omega : targetNat < 2 ^ 64), hal_t]
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next dstReg (read64Mem s.mem (s.reg srcReg))) := by
    rw [← hadd]
    exact execute_LOAD8_RAM next s srcReg dstReg 0#12
      (hboard.of_system (SystemRegistersAgree.setNextPC m pc'))
      (hagree.regs.next pc') (hagree.ram.of_mem_eq rfl)
      (hea ▸ hwin_t) hal_a (hea ▸ hspan_t)
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_gpr_expanded m s hagree hboard 2 inst exp dstReg (read64Mem s.mem (s.reg srcReg)) hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hmod2 hwin2 hwin4' hmap2 hmap4
    half hread2 hrvc inst hdec hret, hb', hag'⟩

private theorem step_c_add {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (offPC : Nat) (hoffPC : offPC + 2 ≤ presetTextBytes p) (hmod : offPC % 2 = 0)
    (half : BitVec 16) (hh : rawHalf p offPC = half)
    (hrvc : isRVC half = true)
    (dst rs2 : Reg) (inst : instruction)
    (hinst : inst = .Make_instruction_C (.C_ADD (.Regidx dst, .Regidx rs2)))
    (hdec : (ext_decode_compressed half).run m = .ok inst m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (presetTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 offPC)
    (hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → offPC + 4 ≤ presetTextBytes p) :
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuPut (cpuAdvance s 2) dst (s.reg dst + s.reg rs2)) := by
  have hread2 : readValue s.mem s.pc 2 = half := by
    rw [hpc]; exact (code_readValue_2 hpl hoffPC).trans hh
  have hwin2 : RAMWindow s.pc 2 := hpc ▸ hpl.1.offset hoffPC
  have hwin4' : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun hal =>
    hpc ▸ hpl.1.offset (hwin4 hal)
  have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 hmod hpl.1 (by omega)
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 hoffPC
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun hal =>
    hpc ▸ code_canReadSpan him hpl.1 (hwin4 hal)
  let exp : instruction := .Make_instruction_R (.RTYPE (.Regidx rs2, .Regidx dst, .Regidx dst, .ADD))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported inst).run next = .ok (.ExecuteAs exp) next := by subst hinst; rfl
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next dst (s.reg dst + s.reg rs2)) := by
    simpa [exp] using exec_RTYPE next s (hagree.regs.next pc') rs2 dst dst .ADD
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_gpr_expanded m s hagree hboard 2 inst exp dst (s.reg dst + s.reg rs2) hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hmod2 hwin2 hwin4' hmap2 hmap4
    half hread2 hrvc inst hdec hret, hb', hag'⟩

private theorem step_load_base {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (offPC : Nat) (hoffPC : offPC + 4 ≤ presetTextBytes p) (hmod : offPC % 2 = 0)
    (word : BitVec 32) (hw : rawWord p offPC = word)
    (hnrvc_w : isRVC (word.extractLsb' 0 16) = false)
    (baseReg dst : Reg) (targetNat : Nat)
    (inst : instruction) (hinst : inst = .Make_instruction_L (.LOAD (0#12, .Regidx baseReg, .Regidx dst, false, 8)))
    (hdec : (ext_decode word).run m = .ok inst m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (presetTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 offPC)
    (htarg : s.reg baseReg = addr targetNat)
    (hfit_t : Fits targetNat 8) (hal_t : targetNat % 8 = 0)
    (hwin_t : RAMWindow (addr targetNat) 8)
    (hspan_t : canReadSpan canRead (addr targetNat) 8 = true) :
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuPut (cpuAdvance s 4) dst (read64Mem s.mem (s.reg baseReg))) := by
  have hread4 : readValue s.mem s.pc 4 = word := by
    rw [hpc]; exact (code_readValue_4 hpl hoffPC).trans hw
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega), rawHalf_eq_rawWord_lo, hw]; exact hnrvc_w
  have hwin4 : RAMWindow s.pc 4 := hpc ▸ hpl.1.offset hoffPC
  have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 hmod hpl.1 (by omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 hoffPC
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by omega)
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := fun _ => by
    rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact code_canReadSpan him hpl.1 (by omega)
  have hadd : s.reg baseReg + (0#12 : BitVec 12).signExtend 64 = s.reg baseReg := by
    rw [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
  have hea : s.reg baseReg + (0#12 : BitVec 12).signExtend 64 = addr targetNat := by rw [hadd, htarg]
  have hal_a : (s.reg baseReg + (0#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [hea]
    simp [addr, Lantern.Reference.addr, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by unfold Fits at hfit_t; omega : targetNat < 2 ^ 64), hal_t]
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  have hret : ∃ m', (retireScalar 4 inst).run m = .ok true m' ∧
      ScalarBoard m' ∧
      StateAgrees canRead m' (cpuPut (cpuAdvance s 4) dst (read64Mem s.mem (s.reg baseReg))) := by
    subst hinst
    refine retire_gpr m s hagree hboard 4 _ dst _ ?_
    rw [← hadd]
    exact execute_LOAD8_RAM next s baseReg dst 0#12
      (hboard.of_system (SystemRegistersAgree.setNextPC m pc'))
      (hagree.regs.next pc') (hagree.ram.of_mem_eq rfl)
      (hea ▸ hwin_t) hal_a (hea ▸ hspan_t)
  obtain ⟨m', hret', hb', hag'⟩ := hret
  exact ⟨m', stepScalar_base m m' s hagree hboard hmod2 hwin4 hmap4 hmap2a hmap2b
    word hread4 hnrvc inst hdec hret', hb', hag'⟩

private theorem step_imLui80 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (offPC : Nat)
    (hoff4 : offPC + 4 ≤ presetTextBytes .mainnet) (hmod : offPC % 2 = 0)
    (hw : rawWord .mainnet offPC = 0x000808b7#32)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced .mainnet base s.mem)
    (him : ∀ q, Within base.toNat (presetTextBytes .mainnet) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 offPC) :
    ∃ m', stepScalar.run m = .ok (some imLui80) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s imLui80) := by
  have hread4 : readValue s.mem s.pc 4 = 0x000808b7#32 := by
    rw [hpc]; exact (code_readValue_4 hpl hoff4).trans hw
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega), rawHalf_eq_rawWord_lo, hw]; decide
  have hwin4 : RAMWindow s.pc 4 := hpc ▸ hpl.1.offset hoff4
  have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 hmod hpl.1 (by omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 hoff4
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by omega)
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := fun _ => by
    rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact code_canReadSpan him hpl.1 (by omega)
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  have hexec : (executeSupported imLui80).run next = .ok (.Retire_Success ()) (writeGpr next 17#5 0x80000#64) := by
    simpa [imLui80, show ((0x00080#20 : BitVec 20) +++ 0#12 : BitVec 32).signExtend 64 = 0x80000#64 from rfl] using
      exec_UTYPE_LUI next 0x00080#20 17#5
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr m s hagree hboard 4 imLui80 17#5 0x80000#64 hexec
  exact ⟨m', stepScalar_base m m' s hagree hboard hmod2 hwin4 hmap4 hmap2a hmap2b
    0x000808b7#32 hread4 hnrvc imLui80 (dec_imLui80 m hboard.bare) hret, hb', hag'⟩

private theorem step_inClui1 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (offPC : Nat)
    (hoff2 : offPC + 2 ≤ presetTextBytes .minimal) (hmod : offPC % 2 = 0)
    (hh : rawHalf .minimal offPC = 0x6885#16)
    (hwin4_cond : is_aligned_vaddr (.Virtaddr (base + BitVec.ofNat 64 offPC)) 4 = true →
      offPC + 4 ≤ presetTextBytes .minimal)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced .minimal base s.mem)
    (him : ∀ q, Within base.toNat (presetTextBytes .minimal) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 offPC) :
    ∃ m', stepScalar.run m = .ok (some inClui1) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s inClui1) := by
  have hread2 : readValue s.mem s.pc 2 = 0x6885#16 := by
    rw [hpc]; exact (code_readValue_2 hpl hoff2).trans hh
  have hwin2 : RAMWindow s.pc 2 := hpc ▸ hpl.1.offset hoff2
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun hal =>
    hpc ▸ hpl.1.offset (hwin4_cond (hpc ▸ hal))
  have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 hmod hpl.1 (by omega)
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 hoff2
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun hal =>
    hpc ▸ code_canReadSpan him hpl.1 (hwin4_cond (hpc ▸ hal))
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

private theorem step_addi17 {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (offPC : Nat) (hoff4 : offPC + 4 ≤ presetTextBytes p) (hmod : offPC % 2 = 0)
    (word : BitVec 32) (hw : rawWord p offPC = word)
    (hnrvc_w : isRVC (word.extractLsb' 0 16) = false)
    (imm : BitVec 12) (imm64 : Addr) (himm : imm.signExtend 64 = imm64)
    (inst : instruction) (hinst : inst = .Make_instruction_I (.ITYPE (imm, .Regidx 17#5, .Regidx 17#5, .ADDI)))
    (hdec : (ext_decode word).run m = .ok inst m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (presetTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 offPC) :
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuPut (cpuAdvance s 4) 17#5 (s.reg 17#5 + imm64)) := by
  have hread4 : readValue s.mem s.pc 4 = word := by
    rw [hpc]; exact (code_readValue_4 hpl hoff4).trans hw
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega), rawHalf_eq_rawWord_lo, hw]; exact hnrvc_w
  have hwin4 : RAMWindow s.pc 4 := hpc ▸ hpl.1.offset hoff4
  have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 hmod hpl.1 (by omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 hoff4
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by omega)
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := fun _ => by
    rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact code_canReadSpan him hpl.1 (by omega)
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  have hexec : (executeSupported inst).run next =
      .ok (.Retire_Success ()) (writeGpr next 17#5 (s.reg 17#5 + imm64)) := by
    have he := exec_ITYPE next s (hagree.regs.next pc') imm 17#5 17#5 .ADDI
    simpa [hinst, himm] using he
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr m s hagree hboard 4 inst 17#5 (s.reg 17#5 + imm64) hexec
  exact ⟨m', stepScalar_base m m' s hagree hboard hmod2 hwin4 hmap4 hmap2a hmap2b
    word hread4 hnrvc inst hdec hret, hb', hag'⟩

private theorem step_it1 {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (presetTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 (tailOff p + 2)) :
    ∃ m', stepScalar.run m = .ok (some it1) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s it1) := by
  have hle2 : tailOff p + 2 + 2 ≤ presetTextBytes p := by cases p <;> decide
  have hev : (tailOff p + 2) % 2 = 0 := by cases p <;> decide
  have hread2 : readValue s.mem s.pc 2 = 0x068e#16 := by
    rw [hpc]; exact (code_readValue_2 hpl hle2).trans (th_t02 p)
  have hwin2 : RAMWindow s.pc 2 := hpc ▸ hpl.1.offset hle2
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun hal => by
    have hna : is_aligned_vaddr (.Virtaddr s.pc) 4 = false := by
      rw [hpc]; exact pc_align4_false hpl.2.1 (by cases p <;> decide) hpl.1 (by cases p <;> decide)
    rw [hna] at hal; cases hal
  have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 hev hpl.1 (by cases p <;> decide)
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 hle2
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun hal => by
    have hna : is_aligned_vaddr (.Virtaddr s.pc) 4 = false := by
      rw [hpc]; exact pc_align4_false hpl.2.1 (by cases p <;> decide) hpl.1 (by cases p <;> decide)
    rw [hna] at hal; cases hal
  let exp : instruction := .Make_instruction_S (.SHIFTIOP (0x03#6, .Regidx 13#5, .Regidx 13#5, .SLLI))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported it1).run next = .ok (.ExecuteAs exp) next := rfl
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next 13#5 (s.reg 13#5 <<< 3)) := by
    simpa [exp] using exec_SHIFTIOP next s (hagree.regs.next pc') 0x03#6 13#5 13#5 .SLLI
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_gpr_expanded m s hagree hboard 2 it1 exp 13#5 (s.reg 13#5 <<< 3) hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hmod2 hwin2 hwin4 hmap2 hmap4
    0x068e#16 hread2 (by decide) it1 (dec_it1 m hboard.bare) hret, hb', hag'⟩

private theorem step_it5 {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr) (targetNat : Nat)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (presetTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 (tailOff p + 12))
    (htarg : s.reg 15#5 = addr targetNat)
    (hfit_t : Fits targetNat 8) (hal_t : targetNat % 8 = 0)
    (hwin_t : RAMWindow (addr targetNat) 8) :
    ∃ m', stepScalar.run m = .ok (some it5) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s it5) := by
  have hle4 : tailOff p + 12 + 4 ≤ presetTextBytes p := by cases p <;> decide
  have hev : (tailOff p + 12) % 2 = 0 := by cases p <;> decide
  have hread4 : readValue s.mem s.pc 4 = 0x0107b023#32 := by
    rw [hpc]; exact (code_readValue_4 hpl hle4).trans (tw_t12 p)
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega), rawHalf_eq_rawWord_lo, tw_t12 p]; decide
  have hwin4 : RAMWindow s.pc 4 := hpc ▸ hpl.1.offset hle4
  have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 hev hpl.1 (by cases p <;> decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 hle4
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by omega)
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := fun _ => by
    rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact code_canReadSpan him hpl.1 (by omega)
  have hadd : s.reg 15#5 + (0#12 : BitVec 12).signExtend 64 = s.reg 15#5 := by
    rw [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
  have hea : s.reg 15#5 + (0#12 : BitVec 12).signExtend 64 = addr targetNat := by rw [hadd, htarg]
  have hal_a : (s.reg 15#5 + (0#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [hea]
    simp [addr, Lantern.Reference.addr, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by unfold Fits at hfit_t; omega : targetNat < 2 ^ 64), hal_t]
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_store_8 m s hagree hboard 16#5 15#5 0#12 (hea ▸ hwin_t) hal_a
  have hag'' : StateAgrees canRead m' (cpuStep s it5) := by
    rw [cpuStep_it5]
    have hmem_eq : store64Mem s.mem (s.reg 15#5) (s.reg 16#5) =
        store64Mem s.mem (s.reg 15#5 + (0#12 : BitVec 12).signExtend 64) (s.reg 16#5) := by
      rw [hadd]
    have hcpu_eq : { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg 15#5) (s.reg 16#5) } =
        { pc := (cpuAdvance s 4).pc, regs := s.regs,
          mem := fun p =>
            if p = s.reg 15#5 + (0#12 : BitVec 12).signExtend 64 + 7#64 then (s.reg 16#5).extractLsb' 56 8
            else if p = s.reg 15#5 + (0#12 : BitVec 12).signExtend 64 + 6#64 then (s.reg 16#5).extractLsb' 48 8
            else if p = s.reg 15#5 + (0#12 : BitVec 12).signExtend 64 + 5#64 then (s.reg 16#5).extractLsb' 40 8
            else if p = s.reg 15#5 + (0#12 : BitVec 12).signExtend 64 + 4#64 then (s.reg 16#5).extractLsb' 32 8
            else if p = s.reg 15#5 + (0#12 : BitVec 12).signExtend 64 + 3#64 then (s.reg 16#5).extractLsb' 24 8
            else if p = s.reg 15#5 + (0#12 : BitVec 12).signExtend 64 + 2#64 then (s.reg 16#5).extractLsb' 16 8
            else if p = s.reg 15#5 + (0#12 : BitVec 12).signExtend 64 + 1#64 then (s.reg 16#5).extractLsb' 8 8
            else if p = s.reg 15#5 + (0#12 : BitVec 12).signExtend 64 then (s.reg 16#5).extractLsb' 0 8
            else s.mem p } := by
      rw [hmem_eq]; rfl
    rw [hcpu_eq]
    exact hag'
  exact ⟨m', stepScalar_base m m' s hagree hboard hmod2 hwin4 hmap4 hmap2a hmap2b
    0x0107b023#32 hread4 hnrvc it5 (dec_it5 m hboard.bare) hret, hb', hag''⟩

private theorem step_it6 {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (presetTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 (tailOff p + 16)) :
    ∃ m', stepScalar.run m = .ok (some it6) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s it6) := by
  have hle2 : tailOff p + 16 + 2 ≤ presetTextBytes p := by cases p <;> decide
  have hle4 : tailOff p + 16 + 4 ≤ presetTextBytes p := by cases p <;> decide
  have hev : (tailOff p + 16) % 2 = 0 := by cases p <;> decide
  have hread2 : readValue s.mem s.pc 2 = 0x4501#16 := by
    rw [hpc]; exact (code_readValue_2 hpl hle2).trans (th_t16 p)
  have hwin2 : RAMWindow s.pc 2 := hpc ▸ hpl.1.offset hle2
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun _ =>
    hpc ▸ hpl.1.offset hle4
  have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 hev hpl.1 (by omega)
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 hle2
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 hle4
  let exp : instruction := .Make_instruction_I (.ITYPE ((0#6).signExtend 12, .Regidx 0#5, .Regidx 10#5, .ADDI))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported it6).run next = .ok (.ExecuteAs exp) next := rfl
  have hexec : (executeSupported exp).run next = .ok (.Retire_Success ()) (writeGpr next 10#5 0#64) := by
    simpa [exp, CPU.reg] using exec_ITYPE next s (hagree.regs.next pc') ((0#6).signExtend 12) 0#5 10#5 .ADDI
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr_expanded m s hagree hboard 2 it6 exp 10#5 0#64 hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hmod2 hwin2 hwin4 hmap2 hmap4
    0x4501#16 hread2 (by decide) it6 (dec_it6 m hboard.bare) hret, hb', hag'⟩

private theorem step_it7 {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (presetTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 (tailOff p + 18))
    (hra_even : (s.reg 1#5).toNat % 2 = 0) :
    ∃ m', stepScalar.run m = .ok (some it7) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s it7) := by
  have hle2 : tailOff p + 18 + 2 ≤ presetTextBytes p := by cases p <;> decide
  have hev : (tailOff p + 18) % 2 = 0 := by cases p <;> decide
  have hread2 : readValue s.mem s.pc 2 = 0x8082#16 := by
    rw [hpc]; exact (code_readValue_2 hpl hle2).trans (th_t18 p)
  have hwin2 : RAMWindow s.pc 2 := hpc ▸ hpl.1.offset hle2
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun hal => by
    have hna : is_aligned_vaddr (.Virtaddr s.pc) 4 = false := by
      rw [hpc]; exact pc_align4_false hpl.2.1 (by cases p <;> decide) hpl.1 (by cases p <;> decide)
    rw [hna] at hal; cases hal
  have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 hev hpl.1 (by omega)
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 hle2
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun hal => by
    have hna : is_aligned_vaddr (.Virtaddr s.pc) 4 = false := by
      rw [hpc]; exact pc_align4_false hpl.2.1 (by cases p <;> decide) hpl.1 (by cases p <;> decide)
    rw [hna] at hal; cases hal
  let fall := (cpuAdvance s 2).pc
  let next := setNextPC m fall
  have hexp : (executeSupported it7).run next =
      .ok (.ExecuteAs (.Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5)))) next := rfl
  have hexec0 := run_JALR_zero next s (hagree.regs.next fall)
    (hboard.of_system (SystemRegistersAgree.setNextPC m fall)) 1#5 0#5 fall (lookup_setNextPC m fall) hra_even
  have hmask : s.reg 1#5 &&& ~~~(1 : Addr) = s.reg 1#5 := mask1_eq_of_even _ hra_even
  have hexec : (executeSupported (.Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5)))).run next =
      .ok (.Retire_Success ())
        (writeGpr (setNextPC next (s.reg 1#5 &&& ~~~(1 : Addr))) 0#5 fall) := by
    rw [hmask]; exact hexec0
  obtain ⟨m', hret, hb', hag'⟩ := retire_jump_expanded m s hagree hboard 2 it7
    (.Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5)))
    (s.reg 1#5 &&& ~~~(1 : Addr)) hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hmod2 hwin2 hwin4 hmap2 hmap4
    0x8082#16 hread2 (by decide) it7 (dec_it7 m hboard.bare) hret, hb', hag'⟩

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

private def expectedReads (e : Env) (m : Lantern.Reference.Memory) (a : Args) :
    List Lantern.Reference.Address :=
  (((List.range 8).map fun j => addr a.index + BitVec.ofNat 64 j) ++
   ((List.range 8).map fun j => addr a.delta + BitVec.ofNat 64 j) ++
   ((List.range 8).map fun j => addr (a.state + balancesOffset a.preset + 8) + BitVec.ofNat 64 j) ++
   ((List.range 8).map fun j => addr (a.state + balancesOffset a.preset) + BitVec.ofNat 64 j) ++
   ((List.range 8).map fun j => addr (targetBalanceAddr m a) + BitVec.ofNat 64 j)).filter
    (pubFilter e)

private def expectedWrites (e : Env) (m : Lantern.Reference.Memory) (a : Args) :
    List Lantern.Reference.Address :=
  ((List.range 8).map fun j => addr (targetBalanceAddr m a) + BitVec.ofNat 64 j).filter
    (pubFilter e)

private theorem lp64d_preserved_ne {r : Nat} (hr : r ∈ lp64dPreservedRegs) :
    BitVec.ofNat 5 r ≠ 0#5 ∧ BitVec.ofNat 5 r ≠ 10#5 ∧ BitVec.ofNat 5 r ≠ 13#5 ∧
    BitVec.ofNat 5 r ≠ 14#5 ∧ BitVec.ofNat 5 r ≠ 15#5 ∧ BitVec.ofNat 5 r ≠ 16#5 ∧
    BitVec.ofNat 5 r ≠ 17#5 := by
  simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro h; have ht := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at ht; omega)

private theorem cpuPut_reg_ne (s : CPU) {r r' : Reg} (h0 : r' ≠ 0#5) (hne : r' ≠ r) (v : Addr) :
    (cpuPut s r v).reg r' = s.reg r' := by
  rw [cpuPut_reg, ite_eq_right (by simpa using h0), ite_eq_right hne]

private theorem cpuPut_reg_eq (s : CPU) {r : Reg} (h0 : r ≠ 0#5) (v : Addr) :
    (cpuPut s r v).reg r = v := by
  rw [cpuPut_reg, ite_eq_right (by simpa using h0), ite_eq_left rfl]

private theorem dataBytes_eq_filter (e : Env) (w : Bool) (evs : List Event) :
    Contract.dataBytes e w evs =
      (((evs.flatMap Event.accesses).filter fun a => a.write == w).flatMap
        DataAccess.addresses).filter (pubFilter e) := rfl

private theorem dataBytes_append (e : Env) (w : Bool) (xs ys : List Event) :
    Contract.dataBytes e w (xs ++ ys) = Contract.dataBytes e w xs ++ Contract.dataBytes e w ys := by
  simp [Contract.dataBytes, List.flatMap_append, List.filter_append]

private theorem calls_append (e : Env) (xs ys : List Event) :
    Contract.calls e (xs ++ ys) = Contract.calls e xs ++ Contract.calls e ys := by
  simp [Contract.calls, List.filterMap_append]

/-! ## Prefix Evaluation (Steps 0..9 -> `tailOff`) -/

private theorem eval_prefix (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hEnt : spec.entry m a) (hImg : HasImage e a.preset)
    (hAdm : Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m) :
    ∃ mMid sMid pfxEvs,
      (∀ mf f tailEvs, SailWalk e.canRead mMid sMid mf f tailEvs →
        SailWalk e.canRead e.sail e.cpu mf f (pfxEvs ++ tailEvs)) ∧
      ScalarBoard mMid ∧
      StateAgrees e.canRead mMid sMid ∧
      sMid.pc = e.base + BitVec.ofNat 64 (tailOff a.preset) ∧
      sMid.mem = m ∧
      sMid.reg 10#5 = addr a.state ∧
      sMid.reg 13#5 = BitVec.ofNat 64 (u64At m a.index) ∧
      sMid.reg 14#5 = BitVec.ofNat 64 (u64At m a.delta) ∧
      sMid.reg 15#5 = BitVec.ofNat 64 (balancesPartOffset m a) ∧
      sMid.reg 1#5 = e.cpu.reg 1#5 ∧
      sMid.reg 2#5 = e.cpu.reg 2#5 ∧
      (∀ r ∈ lp64dPreservedRegs, sMid.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      (∀ ev ∈ pfxEvs, ev.sp = e.cpu.reg 2#5) ∧
      Contract.dataBytes e false pfxEvs =
        (((List.range 8).map fun j => addr a.index + BitVec.ofNat 64 j) ++
         ((List.range 8).map fun j => addr a.delta + BitVec.ofNat 64 j) ++
         ((List.range 8).map fun j => addr (a.state + balancesOffset a.preset + 8) + BitVec.ofNat 64 j) ++
         ((List.range 8).map fun j => addr (a.state + balancesOffset a.preset) + BitVec.ofNat 64 j)).filter
          (pubFilter e) ∧
      Contract.dataBytes e true pfxEvs = [] ∧
      Contract.calls e pfxEvs = [] ∧
      pfxEvs.length = 10 := by
  have hSFit : Fits a.state (beaconStateMinBytes a.preset) := hEnt.2.1
  have hIFit : Fits a.index 8 := hEnt.2.2.2.2.2.2.1
  have hIAl : a.index % 8 = 0 := hEnt.2.2.2.2.2.1
  have hDFit : Fits a.delta 8 := hEnt.2.2.2.2.2.2.2.2.2.1
  have hDAl : a.delta % 8 = 0 := hEnt.2.2.2.2.2.2.2.2.1
  have hSAl : a.state % 8 = 0 := hEnt.1
  have hbo_fits := balancesOffset_fits a.preset
  have hbo_mod := balancesOffset_mod8 a.preset
  have hCntFit : Fits (a.state + balancesOffset a.preset + 8) 8 := by
    unfold Fits at hSFit ⊢; omega
  have hOffFit : Fits (a.state + balancesOffset a.preset) 8 := by
    unfold Fits at hSFit ⊢; omega
  rcases hImg with ⟨_hText, hOff, hView, hBoardPair, hPlaced, hIm, _hExec⟩
  obtain ⟨hb0, hRamAll⟩ := hBoardPair ▸ hAdm.board
  have hv0 : StateAgrees e.canRead e.sail e.cpu := hView ▸ hAdm.view
  have hPl0 : CodePlaced a.preset e.base e.cpu.mem := hPlaced ▸ hAdm.placed
  have hIm0 : ∀ q, Within e.base.toNat (presetTextBytes a.preset) q → e.canRead q 1 = true := hIm ▸ hAdm.imageRead
  have hPc0 : e.cpu.pc = e.base + BitVec.ofNat 64 0 := by rw [hAdm.pc, hOff]
  have hMem0 : e.cpu.mem = m := funext hAdm.memory
  have hPl0m : CodePlaced a.preset e.base m := hMem0 ▸ hPl0
  have ha10 : e.cpu.reg 10#5 = addr a.state := by simpa [argsList, IncreaseBalance.argsList] using hAdm.argRegs 0 (by simp [argsList, IncreaseBalance.argsList])
  have ha11 : e.cpu.reg 11#5 = addr a.index := by simpa [argsList, IncreaseBalance.argsList] using hAdm.argRegs 1 (by simp [argsList, IncreaseBalance.argsList])
  have ha12 : e.cpu.reg 12#5 = addr a.delta := by simpa [argsList, IncreaseBalance.argsList] using hAdm.argRegs 2 (by simp [argsList, IncreaseBalance.argsList])
  have hIdxCan : ∀ j < 8, e.canRead (addr a.index + BitVec.ofNat 64 j) 1 = true := fun j hj =>
    hAdm.readPerm _ (Or.inr (Or.inr (Or.inl (within_of_add hIFit hj))))
  have hWinIdx : RAMWindow (addr a.index) 8 := ramWindow_8_of_pointwise hRamAll _ hIFit hIdxCan
  have hSpanIdx : canReadSpan e.canRead (addr a.index) 8 = true := canReadSpan_of_all _ 8 hIdxCan
  have hDltCan : ∀ j < 8, e.canRead (addr a.delta + BitVec.ofNat 64 j) 1 = true := fun j hj =>
    hAdm.readPerm _ (Or.inr (Or.inr (Or.inr (within_of_add hDFit hj))))
  have hWinDlt : RAMWindow (addr a.delta) 8 := ramWindow_8_of_pointwise hRamAll _ hDFit hDltCan
  have hSpanDlt : canReadSpan e.canRead (addr a.delta) 8 = true := canReadSpan_of_all _ 8 hDltCan
  have hCntCan : ∀ j < 8, e.canRead (addr (a.state + balancesOffset a.preset + 8) + BitVec.ofNat 64 j) 1 = true := fun j hj =>
    hAdm.readPerm _ (Or.inl (within_of_le_add (by omega) (by omega) hSFit hj))
  have hWinCnt : RAMWindow (addr (a.state + balancesOffset a.preset + 8)) 8 := ramWindow_8_of_pointwise hRamAll _ hCntFit hCntCan
  have hSpanCnt : canReadSpan e.canRead (addr (a.state + balancesOffset a.preset + 8)) 8 = true := canReadSpan_of_all _ 8 hCntCan
  have hOffCan : ∀ j < 8, e.canRead (addr (a.state + balancesOffset a.preset) + BitVec.ofNat 64 j) 1 = true := fun j hj =>
    hAdm.readPerm _ (Or.inl (within_of_le_add (by omega) (by omega) hSFit hj))
  have hWinOff : RAMWindow (addr (a.state + balancesOffset a.preset)) 8 := ramWindow_8_of_pointwise hRamAll _ hOffFit hOffCan
  have hSpanOff : canReadSpan e.canRead (addr (a.state + balancesOffset a.preset)) 8 = true := canReadSpan_of_all _ 8 hOffCan

  -- Step 0: c.ld a3, 0(a1)
  obtain ⟨m1, hs0, hb1, hv1⟩ := step_c_ld a.preset e.sail e.cpu e.base 0 (by cases a.preset <;> decide)
    (by decide) 0x6194#16 (th_00 a.preset) (by decide) (.Cregidx 3#3) (.Cregidx 5#3) 11#5 13#5 rfl rfl
    a.index iCldIdx rfl (dec_CldIdx e.sail hb0.bare) hb0 hv0 hPl0 hIm0 hPc0
    (fun _ => by cases a.preset <;> decide) ha11 hIFit hIAl hWinIdx hSpanIdx
  obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = cpuStep e.cpu iCldIdx := ⟨_, rfl⟩
  have hv1' : StateAgrees e.canRead m1 s1 := by rw [hs1_def, cpuStep_iCldIdx]; exact hv1
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 2 := by
    rw [hs1_def, cpuStep_iCldIdx, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hPc0, BitVec.add_assoc]; rfl
  have hs1_mem : s1.mem = m := by rw [hs1_def, cpuStep_iCldIdx, cpuPut_mem, cpuAdvance_mem, hMem0]
  have hs1_pl : CodePlaced a.preset e.base s1.mem := by rw [hs1_mem]; exact hPl0m
  have hs1_13 : s1.reg 13#5 = BitVec.ofNat 64 (u64At m a.index) := by
    rw [hs1_def, cpuStep_iCldIdx, cpuPut_reg_eq _ (by decide), hMem0, ha11]
    exact read64Mem_eq_ofNat_u64At m a.index hIFit
  have hs1_10 : s1.reg 10#5 = addr a.state := by
    rw [hs1_def, cpuStep_iCldIdx, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact ha10
  have hs1_12 : s1.reg 12#5 = addr a.delta := by
    rw [hs1_def, cpuStep_iCldIdx, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact ha12
  have hs1_1 : s1.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs1_def, cpuStep_iCldIdx, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]
  have hs1_2 : s1.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs1_def, cpuStep_iCldIdx, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]
  have hs1_pr : ∀ r ∈ lp64dPreservedRegs, s1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; have ⟨h0, _, hne13, _, _, _, _⟩ := lp64d_preserved_ne hr
    rw [hs1_def, cpuStep_iCldIdx, cpuPut_reg_ne _ h0 hne13, cpuAdvance_reg]

  -- Step 1: c.ld a4, 0(a2)
  obtain ⟨m2, hs1, hb2, hv2⟩ := step_c_ld a.preset m1 s1 e.base 2 (by cases a.preset <;> decide)
    (by decide) 0x6218#16 (th_02 a.preset) (by decide) (.Cregidx 4#3) (.Cregidx 6#3) 12#5 14#5 rfl rfl
    a.delta iCldDlt rfl (dec_CldDlt m1 hb1.bare) hb1 hv1' hs1_pl hIm0 hs1_pc
    (fun hal => by
      have hna : is_aligned_vaddr (.Virtaddr s1.pc) 4 = false := by
        rw [hs1_pc]; exact pc_align4_false hPl0m.2.1 (by decide) hPl0m.1 (by cases a.preset <;> decide)
      rw [hna] at hal; cases hal)
    hs1_12 hDFit hDAl hWinDlt hSpanDlt
  obtain ⟨s2, hs2_def⟩ : ∃ s2, s2 = cpuStep s1 iCldDlt := ⟨_, rfl⟩
  have hv2' : StateAgrees e.canRead m2 s2 := by rw [hs2_def, cpuStep_iCldDlt]; exact hv2
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 4 := by
    rw [hs2_def, cpuStep_iCldDlt, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs1_pc, BitVec.add_assoc]; rfl
  have hs2_mem : s2.mem = m := by rw [hs2_def, cpuStep_iCldDlt, cpuPut_mem, cpuAdvance_mem, hs1_mem]
  have hs2_pl : CodePlaced a.preset e.base s2.mem := by rw [hs2_mem]; exact hPl0m
  have hs2_14 : s2.reg 14#5 = BitVec.ofNat 64 (u64At m a.delta) := by
    rw [hs2_def, cpuStep_iCldDlt, cpuPut_reg_eq _ (by decide), hs1_mem, hs1_12]
    exact read64Mem_eq_ofNat_u64At m a.delta hDFit
  have hs2_13 : s2.reg 13#5 = BitVec.ofNat 64 (u64At m a.index) := by
    rw [hs2_def, cpuStep_iCldDlt, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs1_13
  have hs2_10 : s2.reg 10#5 = addr a.state := by
    rw [hs2_def, cpuStep_iCldDlt, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs1_10
  have hs2_1 : s2.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs2_def, cpuStep_iCldDlt, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs1_1
  have hs2_2 : s2.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs2_def, cpuStep_iCldDlt, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs1_2
  have hs2_pr : ∀ r ∈ lp64dPreservedRegs, s2.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; have ⟨h0, _, _, hne14, _, _, _⟩ := lp64d_preserved_ne hr
    rw [hs2_def, cpuStep_iCldDlt, cpuPut_reg_ne _ h0 hne14, cpuAdvance_reg]; exact hs1_pr r hr
  have hda0 : dataAccessesAt e.cpu iCldIdx = [⟨false, addr a.index, 8⟩] := by
    simp [dataAccessesAt, iCldIdx, ha11]
  have hda1 : dataAccessesAt s1 iCldDlt = [⟨false, addr a.delta, 8⟩] := by
    simp [dataAccessesAt, iCldDlt, hs1_12]

  cases hp : a.preset
  · -- MAINNET (8 more steps: offsets 4, 8, 12, 14, 18, 22, 26, 28 -> 32)
    have hPlM : CodePlaced .mainnet e.base s2.mem := hp ▸ hs2_pl
    have hImM : ∀ q, Within e.base.toNat (presetTextBytes .mainnet) q → e.canRead q 1 = true := hp ▸ hIm0
    -- Step 2: lui a7, 0x80
    obtain ⟨m3, hs2, hb3, hv3⟩ := step_imLui80 m2 s2 e.base 4 (by decide) (by decide) mw_04 hb2 hv2' hPlM hImM hs2_pc
    obtain ⟨s3, hs3_def⟩ : ∃ s3, s3 = cpuStep s2 imLui80 := ⟨_, rfl⟩
    have hv3' : StateAgrees e.canRead m3 s3 := by rw [hs3_def, cpuStep_imLui80]; exact hv3
    have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 8 := by
      rw [hs3_def, cpuStep_imLui80, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs2_pc, BitVec.add_assoc]; rfl
    have hs3_mem : s3.mem = m := by rw [hs3_def, cpuStep_imLui80, cpuPut_mem, cpuAdvance_mem, hs2_mem]
    have hs3_pl : CodePlaced .mainnet e.base s3.mem := by rw [hs3_mem, ← hs2_mem]; exact hPlM
    have hs3_17 : s3.reg 17#5 = 0x80000#64 := by rw [hs3_def, cpuStep_imLui80, cpuPut_reg_eq _ (by decide)]
    have hs3_14 : s3.reg 14#5 = BitVec.ofNat 64 (u64At m a.delta) := by
      rw [hs3_def, cpuStep_imLui80, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs2_14
    have hs3_13 : s3.reg 13#5 = BitVec.ofNat 64 (u64At m a.index) := by
      rw [hs3_def, cpuStep_imLui80, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs2_13
    have hs3_10 : s3.reg 10#5 = addr a.state := by
      rw [hs3_def, cpuStep_imLui80, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs2_10
    have hs3_1 : s3.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs3_def, cpuStep_imLui80, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs2_1
    have hs3_2 : s3.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hs3_def, cpuStep_imLui80, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs2_2
    have hs3_pr : ∀ r ∈ lp64dPreservedRegs, s3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; have ⟨h0, _, _, _, _, _, hne17⟩ := lp64d_preserved_ne hr
      rw [hs3_def, cpuStep_imLui80, cpuPut_reg_ne _ h0 hne17, cpuAdvance_reg]; exact hs2_pr r hr
    -- Step 3: addi a7, a7, 0x140 (off 8 -> 12)
    obtain ⟨m4, hs3, hb4, hv4⟩ := step_addi17 .mainnet m3 s3 e.base 8 (by decide) (by decide)
      0x14088893#32 mw_08 (by decide) 0x140#12 0x140#64 rfl iAddi140 rfl
      (dec_iAddi140 m3 hb3.bare) hb3 hv3' hs3_pl hImM hs3_pc
    obtain ⟨s4, hs4_def⟩ : ∃ s4, s4 = cpuStep s3 iAddi140 := ⟨_, rfl⟩
    have hv4' : StateAgrees e.canRead m4 s4 := by rw [hs4_def, cpuStep_iAddi140]; exact hv4
    have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 12 := by
      rw [hs4_def, cpuStep_iAddi140, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs3_pc, BitVec.add_assoc]; rfl
    have hs4_mem : s4.mem = m := by rw [hs4_def, cpuStep_iAddi140, cpuPut_mem, cpuAdvance_mem, hs3_mem]
    have hs4_pl : CodePlaced .mainnet e.base s4.mem := by rw [hs4_mem, ← hs2_mem]; exact hPlM
    have hs4_17 : s4.reg 17#5 = 0x80140#64 := by
      rw [hs4_def, cpuStep_iAddi140, cpuPut_reg_eq _ (by decide), hs3_17]; decide
    have hs4_14 : s4.reg 14#5 = BitVec.ofNat 64 (u64At m a.delta) := by
      rw [hs4_def, cpuStep_iAddi140, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs3_14
    have hs4_13 : s4.reg 13#5 = BitVec.ofNat 64 (u64At m a.index) := by
      rw [hs4_def, cpuStep_iAddi140, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs3_13
    have hs4_10 : s4.reg 10#5 = addr a.state := by
      rw [hs4_def, cpuStep_iAddi140, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs3_10
    have hs4_1 : s4.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs4_def, cpuStep_iAddi140, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs3_1
    have hs4_2 : s4.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hs4_def, cpuStep_iAddi140, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs3_2
    have hs4_pr : ∀ r ∈ lp64dPreservedRegs, s4.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; have ⟨h0, _, _, _, _, _, hne17⟩ := lp64d_preserved_ne hr
      rw [hs4_def, cpuStep_iAddi140, cpuPut_reg_ne _ h0 hne17, cpuAdvance_reg]; exact hs3_pr r hr
    -- Step 4: c.add a7, a0 (off 12 -> 14)
    obtain ⟨m5, hs4, hb5, hv5⟩ := step_c_add .mainnet m4 s4 e.base 12 (by decide) (by decide)
      0x98aa#16 mh_12 (by decide) 17#5 10#5 iCaddA7 rfl (dec_CaddA7 m4 hb4.bare)
      hb4 hv4' hs4_pl hImM hs4_pc (fun _ => by decide)
    obtain ⟨s5, hs5_def⟩ : ∃ s5, s5 = cpuStep s4 iCaddA7 := ⟨_, rfl⟩
    have hv5' : StateAgrees e.canRead m5 s5 := by rw [hs5_def, cpuStep_iCaddA7]; exact hv5
    have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 14 := by
      rw [hs5_def, cpuStep_iCaddA7, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs4_pc, BitVec.add_assoc]; rfl
    have hs5_mem : s5.mem = m := by rw [hs5_def, cpuStep_iCaddA7, cpuPut_mem, cpuAdvance_mem, hs4_mem]
    have hs5_pl : CodePlaced .mainnet e.base s5.mem := by rw [hs5_mem, ← hs2_mem]; exact hPlM
    have hs5_17 : s5.reg 17#5 = addr (a.state + balancesOffset .mainnet + 8) := by
      rw [hs5_def, cpuStep_iCaddA7, cpuPut_reg_eq _ (by decide), hs4_17, hs4_10]
      simp only [addr, Lantern.Reference.addr, balancesOffset]
      rw [BitVec.add_comm (0x80140#64) (BitVec.ofNat 64 a.state),
        show (0x80140#64 : Addr) = BitVec.ofNat 64 (0x80138 + 8) from by decide,
        ← BitVec.ofNat_add, Nat.add_assoc]
    have hs5_14 : s5.reg 14#5 = BitVec.ofNat 64 (u64At m a.delta) := by
      rw [hs5_def, cpuStep_iCaddA7, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs4_14
    have hs5_13 : s5.reg 13#5 = BitVec.ofNat 64 (u64At m a.index) := by
      rw [hs5_def, cpuStep_iCaddA7, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs4_13
    have hs5_10 : s5.reg 10#5 = addr a.state := by
      rw [hs5_def, cpuStep_iCaddA7, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs4_10
    have hs5_1 : s5.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs5_def, cpuStep_iCaddA7, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs4_1
    have hs5_2 : s5.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hs5_def, cpuStep_iCaddA7, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs4_2
    have hs5_pr : ∀ r ∈ lp64dPreservedRegs, s5.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; have ⟨h0, _, _, _, _, _, hne17⟩ := lp64d_preserved_ne hr
      rw [hs5_def, cpuStep_iCaddA7, cpuPut_reg_ne _ h0 hne17, cpuAdvance_reg]; exact hs4_pr r hr
    -- Step 5: ld a6, 0(a7) (off 14 -> 18)
    have hCntFitM : Fits (a.state + balancesOffset .mainnet + 8) 8 := hp ▸ hCntFit
    have hCntAlM : (a.state + balancesOffset .mainnet + 8) % 8 = 0 := by
      have hm := balancesOffset_mod8 .mainnet; omega
    have hWinCntM : RAMWindow (addr (a.state + balancesOffset .mainnet + 8)) 8 := hp ▸ hWinCnt
    have hSpanCntM : canReadSpan e.canRead (addr (a.state + balancesOffset .mainnet + 8)) 8 = true := hp ▸ hSpanCnt
    obtain ⟨m6, hs5, hb6, hv6⟩ := step_load_base .mainnet m5 s5 e.base 14 (by decide) (by decide)
      0x0008b803#32 mw_14 (by decide) 17#5 16#5 (a.state + balancesOffset .mainnet + 8)
      iLdCnt rfl (dec_LdCnt m5 hb5.bare) hb5 hv5' hs5_pl hImM hs5_pc
      hs5_17 hCntFitM hCntAlM hWinCntM hSpanCntM
    obtain ⟨s6, hs6_def⟩ : ∃ s6, s6 = cpuStep s5 iLdCnt := ⟨_, rfl⟩
    have hv6' : StateAgrees e.canRead m6 s6 := by rw [hs6_def, cpuStep_iLdCnt]; exact hv6
    have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 18 := by
      rw [hs6_def, cpuStep_iLdCnt, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs5_pc, BitVec.add_assoc]; rfl
    have hs6_mem : s6.mem = m := by rw [hs6_def, cpuStep_iLdCnt, cpuPut_mem, cpuAdvance_mem, hs5_mem]
    have hs6_pl : CodePlaced .mainnet e.base s6.mem := by rw [hs6_mem, ← hs2_mem]; exact hPlM
    have hs6_14 : s6.reg 14#5 = BitVec.ofNat 64 (u64At m a.delta) := by
      rw [hs6_def, cpuStep_iLdCnt, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs5_14
    have hs6_13 : s6.reg 13#5 = BitVec.ofNat 64 (u64At m a.index) := by
      rw [hs6_def, cpuStep_iLdCnt, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs5_13
    have hs6_10 : s6.reg 10#5 = addr a.state := by
      rw [hs6_def, cpuStep_iLdCnt, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs5_10
    have hs6_1 : s6.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs6_def, cpuStep_iLdCnt, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs5_1
    have hs6_2 : s6.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hs6_def, cpuStep_iLdCnt, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs5_2
    have hs6_pr : ∀ r ∈ lp64dPreservedRegs, s6.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; have ⟨h0, _, _, _, _, hne16, _⟩ := lp64d_preserved_ne hr
      rw [hs6_def, cpuStep_iLdCnt, cpuPut_reg_ne _ h0 hne16, cpuAdvance_reg]; exact hs5_pr r hr
    -- Step 6: lui a7, 0x80 (off 18 -> 22)
    obtain ⟨m7, hs6, hb7, hv7⟩ := step_imLui80 m6 s6 e.base 18 (by decide) (by decide)
      mw_18 hb6 hv6' hs6_pl hImM hs6_pc
    obtain ⟨s7, hs7_def⟩ : ∃ s7, s7 = cpuStep s6 imLui80 := ⟨_, rfl⟩
    have hv7' : StateAgrees e.canRead m7 s7 := by rw [hs7_def, cpuStep_imLui80]; exact hv7
    have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 22 := by
      rw [hs7_def, cpuStep_imLui80, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs6_pc, BitVec.add_assoc]; rfl
    have hs7_mem : s7.mem = m := by rw [hs7_def, cpuStep_imLui80, cpuPut_mem, cpuAdvance_mem, hs6_mem]
    have hs7_pl : CodePlaced .mainnet e.base s7.mem := by rw [hs7_mem, ← hs2_mem]; exact hPlM
    have hs7_17 : s7.reg 17#5 = 0x80000#64 := by rw [hs7_def, cpuStep_imLui80, cpuPut_reg_eq _ (by decide)]
    have hs7_14 : s7.reg 14#5 = BitVec.ofNat 64 (u64At m a.delta) := by
      rw [hs7_def, cpuStep_imLui80, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs6_14
    have hs7_13 : s7.reg 13#5 = BitVec.ofNat 64 (u64At m a.index) := by
      rw [hs7_def, cpuStep_imLui80, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs6_13
    have hs7_10 : s7.reg 10#5 = addr a.state := by
      rw [hs7_def, cpuStep_imLui80, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs6_10
    have hs7_1 : s7.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs7_def, cpuStep_imLui80, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs6_1
    have hs7_2 : s7.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hs7_def, cpuStep_imLui80, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs6_2
    have hs7_pr : ∀ r ∈ lp64dPreservedRegs, s7.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; have ⟨h0, _, _, _, _, _, hne17⟩ := lp64d_preserved_ne hr
      rw [hs7_def, cpuStep_imLui80, cpuPut_reg_ne _ h0 hne17, cpuAdvance_reg]; exact hs6_pr r hr
    -- Step 7: addi a7, a7, 0x138 (off 22 -> 26)
    obtain ⟨m8, hs7, hb8, hv8⟩ := step_addi17 .mainnet m7 s7 e.base 22 (by decide) (by decide)
      0x13888893#32 mw_22 (by decide) 0x138#12 0x138#64 rfl iAddi138 rfl
      (dec_iAddi138 m7 hb7.bare) hb7 hv7' hs7_pl hImM hs7_pc
    obtain ⟨s8, hs8_def⟩ : ∃ s8, s8 = cpuStep s7 iAddi138 := ⟨_, rfl⟩
    have hv8' : StateAgrees e.canRead m8 s8 := by rw [hs8_def, cpuStep_iAddi138]; exact hv8
    have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 26 := by
      rw [hs8_def, cpuStep_iAddi138, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs7_pc, BitVec.add_assoc]; rfl
    have hs8_mem : s8.mem = m := by rw [hs8_def, cpuStep_iAddi138, cpuPut_mem, cpuAdvance_mem, hs7_mem]
    have hs8_pl : CodePlaced .mainnet e.base s8.mem := by rw [hs8_mem, ← hs2_mem]; exact hPlM
    have hs8_17 : s8.reg 17#5 = 0x80138#64 := by
      rw [hs8_def, cpuStep_iAddi138, cpuPut_reg_eq _ (by decide), hs7_17]; decide
    have hs8_14 : s8.reg 14#5 = BitVec.ofNat 64 (u64At m a.delta) := by
      rw [hs8_def, cpuStep_iAddi138, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs7_14
    have hs8_13 : s8.reg 13#5 = BitVec.ofNat 64 (u64At m a.index) := by
      rw [hs8_def, cpuStep_iAddi138, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs7_13
    have hs8_10 : s8.reg 10#5 = addr a.state := by
      rw [hs8_def, cpuStep_iAddi138, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs7_10
    have hs8_1 : s8.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs8_def, cpuStep_iAddi138, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs7_1
    have hs8_2 : s8.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hs8_def, cpuStep_iAddi138, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs7_2
    have hs8_pr : ∀ r ∈ lp64dPreservedRegs, s8.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; have ⟨h0, _, _, _, _, _, hne17⟩ := lp64d_preserved_ne hr
      rw [hs8_def, cpuStep_iAddi138, cpuPut_reg_ne _ h0 hne17, cpuAdvance_reg]; exact hs7_pr r hr
    -- Step 8: c.add a7, a0 (off 26 -> 28)
    obtain ⟨m9, hs8, hb9, hv9⟩ := step_c_add .mainnet m8 s8 e.base 26 (by decide) (by decide)
      0x98aa#16 mh_26 (by decide) 17#5 10#5 iCaddA7 rfl (dec_CaddA7 m8 hb8.bare)
      hb8 hv8' hs8_pl hImM hs8_pc
      (fun hal => by
        have hna : is_aligned_vaddr (.Virtaddr s8.pc) 4 = false := by
          rw [hs8_pc]; exact pc_align4_false hs8_pl.2.1 (by decide) hs8_pl.1 (by decide)
        rw [hna] at hal; cases hal)
    obtain ⟨s9, hs9_def⟩ : ∃ s9, s9 = cpuStep s8 iCaddA7 := ⟨_, rfl⟩
    have hv9' : StateAgrees e.canRead m9 s9 := by rw [hs9_def, cpuStep_iCaddA7]; exact hv9
    have hs9_pc : s9.pc = e.base + BitVec.ofNat 64 28 := by
      rw [hs9_def, cpuStep_iCaddA7, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs8_pc, BitVec.add_assoc]; rfl
    have hs9_mem : s9.mem = m := by rw [hs9_def, cpuStep_iCaddA7, cpuPut_mem, cpuAdvance_mem, hs8_mem]
    have hs9_pl : CodePlaced .mainnet e.base s9.mem := by rw [hs9_mem, ← hs2_mem]; exact hPlM
    have hs9_17 : s9.reg 17#5 = addr (a.state + balancesOffset .mainnet) := by
      rw [hs9_def, cpuStep_iCaddA7, cpuPut_reg_eq _ (by decide), hs8_17, hs8_10]
      simp only [addr, Lantern.Reference.addr, balancesOffset]
      rw [BitVec.add_comm (0x80138#64) (BitVec.ofNat 64 a.state),
        show (0x80138#64 : Addr) = BitVec.ofNat 64 0x80138 from rfl, ← BitVec.ofNat_add]
    have hs9_14 : s9.reg 14#5 = BitVec.ofNat 64 (u64At m a.delta) := by
      rw [hs9_def, cpuStep_iCaddA7, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs8_14
    have hs9_13 : s9.reg 13#5 = BitVec.ofNat 64 (u64At m a.index) := by
      rw [hs9_def, cpuStep_iCaddA7, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs8_13
    have hs9_10 : s9.reg 10#5 = addr a.state := by
      rw [hs9_def, cpuStep_iCaddA7, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs8_10
    have hs9_1 : s9.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs9_def, cpuStep_iCaddA7, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs8_1
    have hs9_2 : s9.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hs9_def, cpuStep_iCaddA7, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs8_2
    have hs9_pr : ∀ r ∈ lp64dPreservedRegs, s9.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; have ⟨h0, _, _, _, _, _, hne17⟩ := lp64d_preserved_ne hr
      rw [hs9_def, cpuStep_iCaddA7, cpuPut_reg_ne _ h0 hne17, cpuAdvance_reg]; exact hs8_pr r hr
    -- Step 9: ld a5, 0(a7) (off 28 -> 32)
    have hOffFitM : Fits (a.state + balancesOffset .mainnet) 8 := hp ▸ hOffFit
    have hOffAlM : (a.state + balancesOffset .mainnet) % 8 = 0 := by
      have hm := balancesOffset_mod8 .mainnet; omega
    have hWinOffM : RAMWindow (addr (a.state + balancesOffset .mainnet)) 8 := hp ▸ hWinOff
    have hSpanOffM : canReadSpan e.canRead (addr (a.state + balancesOffset .mainnet)) 8 = true := hp ▸ hSpanOff
    obtain ⟨m10, hs9, hb10, hv10⟩ := step_load_base .mainnet m9 s9 e.base 28 (by decide) (by decide)
      0x0008b783#32 mw_28 (by decide) 17#5 15#5 (a.state + balancesOffset .mainnet)
      iLdOff rfl (dec_LdOff m9 hb9.bare) hb9 hv9' hs9_pl hImM hs9_pc
      hs9_17 hOffFitM hOffAlM hWinOffM hSpanOffM
    obtain ⟨s10, hs10_def⟩ : ∃ s10, s10 = cpuStep s9 iLdOff := ⟨_, rfl⟩
    have hv10' : StateAgrees e.canRead m10 s10 := by rw [hs10_def, cpuStep_iLdOff]; exact hv10
    have hs10_pc : s10.pc = e.base + BitVec.ofNat 64 (tailOff a.preset) := by
      rw [hp, tailOff, hs10_def, cpuStep_iLdOff, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs9_pc, BitVec.add_assoc]; rfl
    have hs10_mem : s10.mem = m := by rw [hs10_def, cpuStep_iLdOff, cpuPut_mem, cpuAdvance_mem, hs9_mem]
    have hs10_15 : s10.reg 15#5 = BitVec.ofNat 64 (balancesPartOffset m a) := by
      rw [hs10_def, cpuStep_iLdOff, cpuPut_reg_eq _ (by decide), hs9_mem, hs9_17,
        read64Mem_eq_ofNat_u64At m _ hOffFitM, ← hp]; rfl
    have hs10_14 : s10.reg 14#5 = BitVec.ofNat 64 (u64At m a.delta) := by
      rw [hs10_def, cpuStep_iLdOff, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs9_14
    have hs10_13 : s10.reg 13#5 = BitVec.ofNat 64 (u64At m a.index) := by
      rw [hs10_def, cpuStep_iLdOff, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs9_13
    have hs10_10 : s10.reg 10#5 = addr a.state := by
      rw [hs10_def, cpuStep_iLdOff, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs9_10
    have hs10_1 : s10.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs10_def, cpuStep_iLdOff, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs9_1
    have hs10_2 : s10.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hs10_def, cpuStep_iLdOff, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs9_2
    have hs10_pr : ∀ r ∈ lp64dPreservedRegs, s10.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; have ⟨h0, _, _, _, hne15, _, _⟩ := lp64d_preserved_ne hr
      rw [hs10_def, cpuStep_iLdOff, cpuPut_reg_ne _ h0 hne15, cpuAdvance_reg]; exact hs9_pr r hr
    have hda5 : dataAccessesAt s5 iLdCnt = [⟨false, addr (a.state + balancesOffset a.preset + 8), 8⟩] := by
      simp [dataAccessesAt, iLdCnt, hs5_17, hp]
    have hda9 : dataAccessesAt s9 iLdOff = [⟨false, addr (a.state + balancesOffset a.preset), 8⟩] := by
      simp [dataAccessesAt, iLdOff, hs9_17, hp]
    let pfxEvs : List Event :=
      [⟨e.cpu.pc, e.cpu.reg 2#5, dataAccessesAt e.cpu iCldIdx, none⟩,
       ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 iCldDlt, none⟩,
       ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 imLui80, none⟩,
       ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 iAddi140, none⟩,
       ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 iCaddA7, none⟩,
       ⟨s5.pc, s5.reg 2#5, dataAccessesAt s5 iLdCnt, none⟩,
       ⟨s6.pc, s6.reg 2#5, dataAccessesAt s6 imLui80, none⟩,
       ⟨s7.pc, s7.reg 2#5, dataAccessesAt s7 iAddi138, none⟩,
       ⟨s8.pc, s8.reg 2#5, dataAccessesAt s8 iCaddA7, none⟩,
       ⟨s9.pc, s9.reg 2#5, dataAccessesAt s9 iLdOff, none⟩]
    refine ⟨m10, s10, pfxEvs, fun mf f tailEvs hT =>
      .step rfl hs0 hs1_def hv1'
        (.step rfl hs1 hs2_def hv2'
          (.step rfl hs2 hs3_def hv3'
            (.step rfl hs3 hs4_def hv4'
              (.step rfl hs4 hs5_def hv5'
                (.step rfl hs5 hs6_def hv6'
                  (.step rfl hs6 hs7_def hv7'
                    (.step rfl hs7 hs8_def hv8'
                      (.step rfl hs8 hs9_def hv9'
                        (.step rfl hs9 hs10_def hv10' hT))))))))),
      hb10, hv10', hp ▸ hs10_pc, hs10_mem, hs10_10, hs10_13, hs10_14, hs10_15,
      hs10_1, hs10_2, hs10_pr, ?_, ?_, ?_, ?_, rfl⟩
    · intro ev hev
      simp only [pfxEvs, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | rfl | exact hs1_2 | exact hs2_2 | exact hs3_2 | exact hs4_2 | exact hs5_2 |
          exact hs6_2 | exact hs7_2 | exact hs8_2 | exact hs9_2
    · rw [dataBytes_eq_filter]
      simp [pfxEvs, ha11, hs1_12, hs5_17, hs9_17, dataAccessesAt, DataAccess.addresses, List.append_assoc]
    · rw [dataBytes_eq_filter]
      simp [pfxEvs, dataAccessesAt]
    · simp [Contract.calls, pfxEvs]
  · -- MINIMAL (8 more steps: offsets 4, 6, 10, 12, 16, 18, 22, 24 -> 28)
    have hPlN : CodePlaced .minimal e.base s2.mem := hp ▸ hs2_pl
    have hImN : ∀ q, Within e.base.toNat (presetTextBytes .minimal) q → e.canRead q 1 = true := hp ▸ hIm0
    -- Step 2: c.lui a7, 1 (off 4 -> 6)
    obtain ⟨m3, hs2, hb3, hv3⟩ := step_inClui1 m2 s2 e.base 4 (by decide) (by decide)
      nh_04 (fun _ => by decide) hb2 hv2' hPlN hImN hs2_pc
    obtain ⟨s3, hs3_def⟩ : ∃ s3, s3 = cpuStep s2 inClui1 := ⟨_, rfl⟩
    have hv3' : StateAgrees e.canRead m3 s3 := by rw [hs3_def, cpuStep_inClui1]; exact hv3
    have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 6 := by
      rw [hs3_def, cpuStep_inClui1, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs2_pc, BitVec.add_assoc]; rfl
    have hs3_mem : s3.mem = m := by rw [hs3_def, cpuStep_inClui1, cpuPut_mem, cpuAdvance_mem, hs2_mem]
    have hs3_pl : CodePlaced .minimal e.base s3.mem := by rw [hs3_mem, ← hs2_mem]; exact hPlN
    have hs3_17 : s3.reg 17#5 = 0x1000#64 := by rw [hs3_def, cpuStep_inClui1, cpuPut_reg_eq _ (by decide)]
    have hs3_14 : s3.reg 14#5 = BitVec.ofNat 64 (u64At m a.delta) := by
      rw [hs3_def, cpuStep_inClui1, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs2_14
    have hs3_13 : s3.reg 13#5 = BitVec.ofNat 64 (u64At m a.index) := by
      rw [hs3_def, cpuStep_inClui1, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs2_13
    have hs3_10 : s3.reg 10#5 = addr a.state := by
      rw [hs3_def, cpuStep_inClui1, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs2_10
    have hs3_1 : s3.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs3_def, cpuStep_inClui1, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs2_1
    have hs3_2 : s3.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hs3_def, cpuStep_inClui1, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs2_2
    have hs3_pr : ∀ r ∈ lp64dPreservedRegs, s3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; have ⟨h0, _, _, _, _, _, hne17⟩ := lp64d_preserved_ne hr
      rw [hs3_def, cpuStep_inClui1, cpuPut_reg_ne _ h0 hne17, cpuAdvance_reg]; exact hs2_pr r hr
    -- Step 3: addi a7, a7, 0x140 (off 6 -> 10)
    obtain ⟨m4, hs3, hb4, hv4⟩ := step_addi17 .minimal m3 s3 e.base 6 (by decide) (by decide)
      0x14088893#32 nw_06 (by decide) 0x140#12 0x140#64 rfl iAddi140 rfl
      (dec_iAddi140 m3 hb3.bare) hb3 hv3' hs3_pl hImN hs3_pc
    obtain ⟨s4, hs4_def⟩ : ∃ s4, s4 = cpuStep s3 iAddi140 := ⟨_, rfl⟩
    have hv4' : StateAgrees e.canRead m4 s4 := by rw [hs4_def, cpuStep_iAddi140]; exact hv4
    have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 10 := by
      rw [hs4_def, cpuStep_iAddi140, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs3_pc, BitVec.add_assoc]; rfl
    have hs4_mem : s4.mem = m := by rw [hs4_def, cpuStep_iAddi140, cpuPut_mem, cpuAdvance_mem, hs3_mem]
    have hs4_pl : CodePlaced .minimal e.base s4.mem := by rw [hs4_mem, ← hs2_mem]; exact hPlN
    have hs4_17 : s4.reg 17#5 = 0x1140#64 := by
      rw [hs4_def, cpuStep_iAddi140, cpuPut_reg_eq _ (by decide), hs3_17]; decide
    have hs4_14 : s4.reg 14#5 = BitVec.ofNat 64 (u64At m a.delta) := by
      rw [hs4_def, cpuStep_iAddi140, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs3_14
    have hs4_13 : s4.reg 13#5 = BitVec.ofNat 64 (u64At m a.index) := by
      rw [hs4_def, cpuStep_iAddi140, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs3_13
    have hs4_10 : s4.reg 10#5 = addr a.state := by
      rw [hs4_def, cpuStep_iAddi140, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs3_10
    have hs4_1 : s4.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs4_def, cpuStep_iAddi140, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs3_1
    have hs4_2 : s4.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hs4_def, cpuStep_iAddi140, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs3_2
    have hs4_pr : ∀ r ∈ lp64dPreservedRegs, s4.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; have ⟨h0, _, _, _, _, _, hne17⟩ := lp64d_preserved_ne hr
      rw [hs4_def, cpuStep_iAddi140, cpuPut_reg_ne _ h0 hne17, cpuAdvance_reg]; exact hs3_pr r hr
    -- Step 4: c.add a7, a0 (off 10 -> 12)
    obtain ⟨m5, hs4, hb5, hv5⟩ := step_c_add .minimal m4 s4 e.base 10 (by decide) (by decide)
      0x98aa#16 nh_10 (by decide) 17#5 10#5 iCaddA7 rfl (dec_CaddA7 m4 hb4.bare)
      hb4 hv4' hs4_pl hImN hs4_pc
      (fun hal => by
        have hna : is_aligned_vaddr (.Virtaddr s4.pc) 4 = false := by
          rw [hs4_pc]; exact pc_align4_false hs4_pl.2.1 (by decide) hs4_pl.1 (by decide)
        rw [hna] at hal; cases hal)
    obtain ⟨s5, hs5_def⟩ : ∃ s5, s5 = cpuStep s4 iCaddA7 := ⟨_, rfl⟩
    have hv5' : StateAgrees e.canRead m5 s5 := by rw [hs5_def, cpuStep_iCaddA7]; exact hv5
    have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 12 := by
      rw [hs5_def, cpuStep_iCaddA7, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs4_pc, BitVec.add_assoc]; rfl
    have hs5_mem : s5.mem = m := by rw [hs5_def, cpuStep_iCaddA7, cpuPut_mem, cpuAdvance_mem, hs4_mem]
    have hs5_pl : CodePlaced .minimal e.base s5.mem := by rw [hs5_mem, ← hs2_mem]; exact hPlN
    have hs5_17 : s5.reg 17#5 = addr (a.state + balancesOffset .minimal + 8) := by
      rw [hs5_def, cpuStep_iCaddA7, cpuPut_reg_eq _ (by decide), hs4_17, hs4_10]
      simp only [addr, Lantern.Reference.addr, balancesOffset]
      rw [BitVec.add_comm (0x1140#64) (BitVec.ofNat 64 a.state),
        show (0x1140#64 : Addr) = BitVec.ofNat 64 (0x1138 + 8) from by decide,
        ← BitVec.ofNat_add, Nat.add_assoc]
    have hs5_14 : s5.reg 14#5 = BitVec.ofNat 64 (u64At m a.delta) := by
      rw [hs5_def, cpuStep_iCaddA7, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs4_14
    have hs5_13 : s5.reg 13#5 = BitVec.ofNat 64 (u64At m a.index) := by
      rw [hs5_def, cpuStep_iCaddA7, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs4_13
    have hs5_10 : s5.reg 10#5 = addr a.state := by
      rw [hs5_def, cpuStep_iCaddA7, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs4_10
    have hs5_1 : s5.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs5_def, cpuStep_iCaddA7, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs4_1
    have hs5_2 : s5.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hs5_def, cpuStep_iCaddA7, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs4_2
    have hs5_pr : ∀ r ∈ lp64dPreservedRegs, s5.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; have ⟨h0, _, _, _, _, _, hne17⟩ := lp64d_preserved_ne hr
      rw [hs5_def, cpuStep_iCaddA7, cpuPut_reg_ne _ h0 hne17, cpuAdvance_reg]; exact hs4_pr r hr
    -- Step 5: ld a6, 0(a7) (off 12 -> 16)
    have hCntFitN : Fits (a.state + balancesOffset .minimal + 8) 8 := hp ▸ hCntFit
    have hCntAlN : (a.state + balancesOffset .minimal + 8) % 8 = 0 := by
      have hm := balancesOffset_mod8 .minimal; omega
    have hWinCntN : RAMWindow (addr (a.state + balancesOffset .minimal + 8)) 8 := hp ▸ hWinCnt
    have hSpanCntN : canReadSpan e.canRead (addr (a.state + balancesOffset .minimal + 8)) 8 = true := hp ▸ hSpanCnt
    obtain ⟨m6, hs5, hb6, hv6⟩ := step_load_base .minimal m5 s5 e.base 12 (by decide) (by decide)
      0x0008b803#32 nw_12 (by decide) 17#5 16#5 (a.state + balancesOffset .minimal + 8)
      iLdCnt rfl (dec_LdCnt m5 hb5.bare) hb5 hv5' hs5_pl hImN hs5_pc
      hs5_17 hCntFitN hCntAlN hWinCntN hSpanCntN
    obtain ⟨s6, hs6_def⟩ : ∃ s6, s6 = cpuStep s5 iLdCnt := ⟨_, rfl⟩
    have hv6' : StateAgrees e.canRead m6 s6 := by rw [hs6_def, cpuStep_iLdCnt]; exact hv6
    have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 16 := by
      rw [hs6_def, cpuStep_iLdCnt, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs5_pc, BitVec.add_assoc]; rfl
    have hs6_mem : s6.mem = m := by rw [hs6_def, cpuStep_iLdCnt, cpuPut_mem, cpuAdvance_mem, hs5_mem]
    have hs6_pl : CodePlaced .minimal e.base s6.mem := by rw [hs6_mem, ← hs2_mem]; exact hPlN
    have hs6_14 : s6.reg 14#5 = BitVec.ofNat 64 (u64At m a.delta) := by
      rw [hs6_def, cpuStep_iLdCnt, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs5_14
    have hs6_13 : s6.reg 13#5 = BitVec.ofNat 64 (u64At m a.index) := by
      rw [hs6_def, cpuStep_iLdCnt, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs5_13
    have hs6_10 : s6.reg 10#5 = addr a.state := by
      rw [hs6_def, cpuStep_iLdCnt, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs5_10
    have hs6_1 : s6.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs6_def, cpuStep_iLdCnt, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs5_1
    have hs6_2 : s6.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hs6_def, cpuStep_iLdCnt, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs5_2
    have hs6_pr : ∀ r ∈ lp64dPreservedRegs, s6.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; have ⟨h0, _, _, _, _, hne16, _⟩ := lp64d_preserved_ne hr
      rw [hs6_def, cpuStep_iLdCnt, cpuPut_reg_ne _ h0 hne16, cpuAdvance_reg]; exact hs5_pr r hr
    -- Step 6: c.lui a7, 1 (off 16 -> 18)
    obtain ⟨m7, hs6, hb7, hv7⟩ := step_inClui1 m6 s6 e.base 16 (by decide) (by decide)
      nh_16 (fun _ => by decide) hb6 hv6' hs6_pl hImN hs6_pc
    obtain ⟨s7, hs7_def⟩ : ∃ s7, s7 = cpuStep s6 inClui1 := ⟨_, rfl⟩
    have hv7' : StateAgrees e.canRead m7 s7 := by rw [hs7_def, cpuStep_inClui1]; exact hv7
    have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 18 := by
      rw [hs7_def, cpuStep_inClui1, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs6_pc, BitVec.add_assoc]; rfl
    have hs7_mem : s7.mem = m := by rw [hs7_def, cpuStep_inClui1, cpuPut_mem, cpuAdvance_mem, hs6_mem]
    have hs7_pl : CodePlaced .minimal e.base s7.mem := by rw [hs7_mem, ← hs2_mem]; exact hPlN
    have hs7_17 : s7.reg 17#5 = 0x1000#64 := by rw [hs7_def, cpuStep_inClui1, cpuPut_reg_eq _ (by decide)]
    have hs7_14 : s7.reg 14#5 = BitVec.ofNat 64 (u64At m a.delta) := by
      rw [hs7_def, cpuStep_inClui1, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs6_14
    have hs7_13 : s7.reg 13#5 = BitVec.ofNat 64 (u64At m a.index) := by
      rw [hs7_def, cpuStep_inClui1, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs6_13
    have hs7_10 : s7.reg 10#5 = addr a.state := by
      rw [hs7_def, cpuStep_inClui1, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs6_10
    have hs7_1 : s7.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs7_def, cpuStep_inClui1, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs6_1
    have hs7_2 : s7.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hs7_def, cpuStep_inClui1, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs6_2
    have hs7_pr : ∀ r ∈ lp64dPreservedRegs, s7.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; have ⟨h0, _, _, _, _, _, hne17⟩ := lp64d_preserved_ne hr
      rw [hs7_def, cpuStep_inClui1, cpuPut_reg_ne _ h0 hne17, cpuAdvance_reg]; exact hs6_pr r hr
    -- Step 7: addi a7, a7, 0x138 (off 18 -> 22)
    obtain ⟨m8, hs7, hb8, hv8⟩ := step_addi17 .minimal m7 s7 e.base 18 (by decide) (by decide)
      0x13888893#32 nw_18 (by decide) 0x138#12 0x138#64 rfl iAddi138 rfl
      (dec_iAddi138 m7 hb7.bare) hb7 hv7' hs7_pl hImN hs7_pc
    obtain ⟨s8, hs8_def⟩ : ∃ s8, s8 = cpuStep s7 iAddi138 := ⟨_, rfl⟩
    have hv8' : StateAgrees e.canRead m8 s8 := by rw [hs8_def, cpuStep_iAddi138]; exact hv8
    have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 22 := by
      rw [hs8_def, cpuStep_iAddi138, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs7_pc, BitVec.add_assoc]; rfl
    have hs8_mem : s8.mem = m := by rw [hs8_def, cpuStep_iAddi138, cpuPut_mem, cpuAdvance_mem, hs7_mem]
    have hs8_pl : CodePlaced .minimal e.base s8.mem := by rw [hs8_mem, ← hs2_mem]; exact hPlN
    have hs8_17 : s8.reg 17#5 = 0x1138#64 := by
      rw [hs8_def, cpuStep_iAddi138, cpuPut_reg_eq _ (by decide), hs7_17]; decide
    have hs8_14 : s8.reg 14#5 = BitVec.ofNat 64 (u64At m a.delta) := by
      rw [hs8_def, cpuStep_iAddi138, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs7_14
    have hs8_13 : s8.reg 13#5 = BitVec.ofNat 64 (u64At m a.index) := by
      rw [hs8_def, cpuStep_iAddi138, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs7_13
    have hs8_10 : s8.reg 10#5 = addr a.state := by
      rw [hs8_def, cpuStep_iAddi138, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs7_10
    have hs8_1 : s8.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs8_def, cpuStep_iAddi138, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs7_1
    have hs8_2 : s8.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hs8_def, cpuStep_iAddi138, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs7_2
    have hs8_pr : ∀ r ∈ lp64dPreservedRegs, s8.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; have ⟨h0, _, _, _, _, _, hne17⟩ := lp64d_preserved_ne hr
      rw [hs8_def, cpuStep_iAddi138, cpuPut_reg_ne _ h0 hne17, cpuAdvance_reg]; exact hs7_pr r hr
    -- Step 8: c.add a7, a0 (off 22 -> 24)
    obtain ⟨m9, hs8, hb9, hv9⟩ := step_c_add .minimal m8 s8 e.base 22 (by decide) (by decide)
      0x98aa#16 nh_22 (by decide) 17#5 10#5 iCaddA7 rfl (dec_CaddA7 m8 hb8.bare)
      hb8 hv8' hs8_pl hImN hs8_pc
      (fun hal => by
        have hna : is_aligned_vaddr (.Virtaddr s8.pc) 4 = false := by
          rw [hs8_pc]; exact pc_align4_false hs8_pl.2.1 (by decide) hs8_pl.1 (by decide)
        rw [hna] at hal; cases hal)
    obtain ⟨s9, hs9_def⟩ : ∃ s9, s9 = cpuStep s8 iCaddA7 := ⟨_, rfl⟩
    have hv9' : StateAgrees e.canRead m9 s9 := by rw [hs9_def, cpuStep_iCaddA7]; exact hv9
    have hs9_pc : s9.pc = e.base + BitVec.ofNat 64 24 := by
      rw [hs9_def, cpuStep_iCaddA7, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs8_pc, BitVec.add_assoc]; rfl
    have hs9_mem : s9.mem = m := by rw [hs9_def, cpuStep_iCaddA7, cpuPut_mem, cpuAdvance_mem, hs8_mem]
    have hs9_pl : CodePlaced .minimal e.base s9.mem := by rw [hs9_mem, ← hs2_mem]; exact hPlN
    have hs9_17 : s9.reg 17#5 = addr (a.state + balancesOffset .minimal) := by
      rw [hs9_def, cpuStep_iCaddA7, cpuPut_reg_eq _ (by decide), hs8_17, hs8_10]
      simp only [addr, Lantern.Reference.addr, balancesOffset]
      rw [BitVec.add_comm (0x1138#64) (BitVec.ofNat 64 a.state),
        show (0x1138#64 : Addr) = BitVec.ofNat 64 0x1138 from rfl, ← BitVec.ofNat_add]
    have hs9_14 : s9.reg 14#5 = BitVec.ofNat 64 (u64At m a.delta) := by
      rw [hs9_def, cpuStep_iCaddA7, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs8_14
    have hs9_13 : s9.reg 13#5 = BitVec.ofNat 64 (u64At m a.index) := by
      rw [hs9_def, cpuStep_iCaddA7, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs8_13
    have hs9_10 : s9.reg 10#5 = addr a.state := by
      rw [hs9_def, cpuStep_iCaddA7, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs8_10
    have hs9_1 : s9.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs9_def, cpuStep_iCaddA7, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs8_1
    have hs9_2 : s9.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hs9_def, cpuStep_iCaddA7, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs8_2
    have hs9_pr : ∀ r ∈ lp64dPreservedRegs, s9.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; have ⟨h0, _, _, _, _, _, hne17⟩ := lp64d_preserved_ne hr
      rw [hs9_def, cpuStep_iCaddA7, cpuPut_reg_ne _ h0 hne17, cpuAdvance_reg]; exact hs8_pr r hr
    -- Step 9: ld a5, 0(a7) (off 24 -> 28)
    have hOffFitN : Fits (a.state + balancesOffset .minimal) 8 := hp ▸ hOffFit
    have hOffAlN : (a.state + balancesOffset .minimal) % 8 = 0 := by
      have hm := balancesOffset_mod8 .minimal; omega
    have hWinOffN : RAMWindow (addr (a.state + balancesOffset .minimal)) 8 := hp ▸ hWinOff
    have hSpanOffN : canReadSpan e.canRead (addr (a.state + balancesOffset .minimal)) 8 = true := hp ▸ hSpanOff
    obtain ⟨m10, hs9, hb10, hv10⟩ := step_load_base .minimal m9 s9 e.base 24 (by decide) (by decide)
      0x0008b783#32 nw_24 (by decide) 17#5 15#5 (a.state + balancesOffset .minimal)
      iLdOff rfl (dec_LdOff m9 hb9.bare) hb9 hv9' hs9_pl hImN hs9_pc
      hs9_17 hOffFitN hOffAlN hWinOffN hSpanOffN
    obtain ⟨s10, hs10_def⟩ : ∃ s10, s10 = cpuStep s9 iLdOff := ⟨_, rfl⟩
    have hv10' : StateAgrees e.canRead m10 s10 := by rw [hs10_def, cpuStep_iLdOff]; exact hv10
    have hs10_pc : s10.pc = e.base + BitVec.ofNat 64 (tailOff a.preset) := by
      rw [hp, tailOff, hs10_def, cpuStep_iLdOff, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs9_pc, BitVec.add_assoc]; rfl
    have hs10_mem : s10.mem = m := by rw [hs10_def, cpuStep_iLdOff, cpuPut_mem, cpuAdvance_mem, hs9_mem]
    have hs10_15 : s10.reg 15#5 = BitVec.ofNat 64 (balancesPartOffset m a) := by
      rw [hs10_def, cpuStep_iLdOff, cpuPut_reg_eq _ (by decide), hs9_mem, hs9_17,
        read64Mem_eq_ofNat_u64At m _ hOffFitN, ← hp]; rfl
    have hs10_14 : s10.reg 14#5 = BitVec.ofNat 64 (u64At m a.delta) := by
      rw [hs10_def, cpuStep_iLdOff, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs9_14
    have hs10_13 : s10.reg 13#5 = BitVec.ofNat 64 (u64At m a.index) := by
      rw [hs10_def, cpuStep_iLdOff, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs9_13
    have hs10_10 : s10.reg 10#5 = addr a.state := by
      rw [hs10_def, cpuStep_iLdOff, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs9_10
    have hs10_1 : s10.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs10_def, cpuStep_iLdOff, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs9_1
    have hs10_2 : s10.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hs10_def, cpuStep_iLdOff, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs9_2
    have hs10_pr : ∀ r ∈ lp64dPreservedRegs, s10.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; have ⟨h0, _, _, _, hne15, _, _⟩ := lp64d_preserved_ne hr
      rw [hs10_def, cpuStep_iLdOff, cpuPut_reg_ne _ h0 hne15, cpuAdvance_reg]; exact hs9_pr r hr
    have hda5 : dataAccessesAt s5 iLdCnt = [⟨false, addr (a.state + balancesOffset a.preset + 8), 8⟩] := by
      simp [dataAccessesAt, iLdCnt, hs5_17, hp]
    have hda9 : dataAccessesAt s9 iLdOff = [⟨false, addr (a.state + balancesOffset a.preset), 8⟩] := by
      simp [dataAccessesAt, iLdOff, hs9_17, hp]
    let pfxEvs : List Event :=
      [⟨e.cpu.pc, e.cpu.reg 2#5, dataAccessesAt e.cpu iCldIdx, none⟩,
       ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 iCldDlt, none⟩,
       ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 inClui1, none⟩,
       ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 iAddi140, none⟩,
       ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 iCaddA7, none⟩,
       ⟨s5.pc, s5.reg 2#5, dataAccessesAt s5 iLdCnt, none⟩,
       ⟨s6.pc, s6.reg 2#5, dataAccessesAt s6 inClui1, none⟩,
       ⟨s7.pc, s7.reg 2#5, dataAccessesAt s7 iAddi138, none⟩,
       ⟨s8.pc, s8.reg 2#5, dataAccessesAt s8 iCaddA7, none⟩,
       ⟨s9.pc, s9.reg 2#5, dataAccessesAt s9 iLdOff, none⟩]
    refine ⟨m10, s10, pfxEvs, fun mf f tailEvs hT =>
      .step rfl hs0 hs1_def hv1'
        (.step rfl hs1 hs2_def hv2'
          (.step rfl hs2 hs3_def hv3'
            (.step rfl hs3 hs4_def hv4'
              (.step rfl hs4 hs5_def hv5'
                (.step rfl hs5 hs6_def hv6'
                  (.step rfl hs6 hs7_def hv7'
                    (.step rfl hs7 hs8_def hv8'
                      (.step rfl hs8 hs9_def hv9'
                        (.step rfl hs9 hs10_def hv10' hT))))))))),
      hb10, hv10', hp ▸ hs10_pc, hs10_mem, hs10_10, hs10_13, hs10_14, hs10_15,
      hs10_1, hs10_2, hs10_pr, ?_, ?_, ?_, ?_, rfl⟩
    · intro ev hev
      simp only [pfxEvs, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | rfl | exact hs1_2 | exact hs2_2 | exact hs3_2 | exact hs4_2 | exact hs5_2 |
          exact hs6_2 | exact hs7_2 | exact hs8_2 | exact hs9_2
    · rw [dataBytes_eq_filter]
      simp [pfxEvs, ha11, hs1_12, hs5_17, hs9_17, dataAccessesAt, DataAccess.addresses, List.append_assoc]
    · rw [dataBytes_eq_filter]
      simp [pfxEvs, dataAccessesAt]
    · simp [Contract.calls, pfxEvs]

/-! ## Full-Function Execution & Spec Guarantees -/

private theorem bv64_shl3 (n : Nat) :
    BitVec.ofNat 64 n <<< 3 = BitVec.ofNat 64 (8 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_mul_mod, show 2 ^ 3 = 8 from rfl, Nat.mul_comm n 8]

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hEnt : spec.entry m a) (hImg : HasImage e a.preset)
    (hAdm : Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m) :
    ∃ mf f evs,
      SailWalk e.canRead e.sail e.cpu mf f evs ∧
      spec.Guarantees .riscv64 stepBound (Lantern.Proofs.RISCV64.Contract.stack e) m a
        (Contract.project e f evs) ∧
      Returned e ⟨mf, f⟩ ∧
      (Contract.project e f evs).reads = expectedReads e m a ∧
      (Contract.project e f evs).writes = expectedWrites e m a ∧
      (Contract.project e f evs).calls = [] ∧
      (Contract.project e f evs).effects = [] ∧
      (Contract.project e f evs).steps = stepBound m a := by
  have hEntCopy := hEnt
  have hst_fit : Fits a.state (beaconStateMinBytes a.preset) := hEnt.2.1
  have hbal_fit : Fits (targetBalanceAddr m a) 8 := target_fits hEnt
  have hbal_al : targetBalanceAddr m a % 8 = 0 := by
    rcases hEnt with ⟨hsa, _, hboa, _, _, _, _, _, _⟩
    unfold targetBalanceAddr balanceAddr; omega
  have hnoOv : u64At m (targetBalanceAddr m a) + u64At m a.delta < 2 ^ 64 :=
    hEnt.2.2.2.2.2.2.2.2.2.2.2.2
  have ⟨_hText, _hOff, _hView, hBoardPair, hPlaced, hIm, _hExec⟩ := hImg
  obtain ⟨_hb0, hRamAll⟩ := hBoardPair ▸ hAdm.board
  have hIm0 : ∀ q, Within e.base.toNat (presetTextBytes a.preset) q → e.canRead q 1 = true :=
    hIm ▸ hAdm.imageRead
  obtain ⟨m10, s10, pfxEvs, hPfxWalk, hb10, hv10, hs10_pc, hs10_mem, hs10_10, hs10_13, hs10_14, hs10_15,
    hs10_1, hs10_2, hs10_pr, hpfxSp, hpfxRd, hpfxWr, hpfxCl, hpfxLen⟩ :=
    eval_prefix e m a hEnt hImg hAdm
  have hs10_pl : CodePlaced a.preset e.base s10.mem := by rw [hs10_mem, ← funext hAdm.memory]; exact hPlaced ▸ hAdm.placed
  have hBalCan : ∀ j < 8, e.canRead (addr (targetBalanceAddr m a) + BitVec.ofNat 64 j) 1 = true := fun j hj => by
    refine hAdm.readPerm _ (Or.inr (Or.inl ?_))
    rcases hEnt with ⟨_, _, _, _, _, _, _, hidx, _⟩
    have hlt : targetBalanceAddr m a + j < 2 ^ 64 := by unfold Fits at hbal_fit; omega
    rw [addr_add_nat (targetBalanceAddr m a) j hlt]
    unfold Within targetBalanceAddr balanceAddr at *
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega
  have hWinBal : RAMWindow (addr (targetBalanceAddr m a)) 8 :=
    ramWindow_8_of_pointwise hRamAll _ hbal_fit hBalCan
  have hSpanBal : canReadSpan e.canRead (addr (targetBalanceAddr m a)) 8 = true :=
    canReadSpan_of_all _ 8 hBalCan
  -- Tail Step 0 (step 10): c.add a5, a0 (tailOff + 0 -> tailOff + 2)
  obtain ⟨m11, hst0, hb11, hv11⟩ := step_c_add a.preset m10 s10 e.base (tailOff a.preset)
    (by cases a.preset <;> decide) (by cases a.preset <;> decide)
    0x97aa#16 (th_t00 a.preset) (by decide) 15#5 10#5 it0 rfl (dec_it0 m10 hb10.bare)
    hb10 hv10 hs10_pl hIm0 hs10_pc (fun _ => by cases a.preset <;> decide)
  obtain ⟨s11, hs11_def⟩ : ∃ s11, s11 = cpuStep s10 it0 := ⟨_, rfl⟩
  have hv11' : StateAgrees e.canRead m11 s11 := by rw [hs11_def, cpuStep_it0]; exact hv11
  have hs11_pc : s11.pc = e.base + BitVec.ofNat 64 (tailOff a.preset + 2) := by
    rw [hs11_def, cpuStep_it0, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs10_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs11_mem : s11.mem = m := by rw [hs11_def, cpuStep_it0, cpuPut_mem, cpuAdvance_mem, hs10_mem]
  have hs11_pl : CodePlaced a.preset e.base s11.mem := by rw [hs11_mem, ← hs10_mem]; exact hs10_pl
  have hs11_15 : s11.reg 15#5 = BitVec.ofNat 64 (a.state + balancesPartOffset m a) := by
    rw [hs11_def, cpuStep_it0, cpuPut_reg_eq _ (by decide), hs10_15, hs10_10]
    simp only [addr, Lantern.Reference.addr]
    rw [BitVec.add_comm, ← BitVec.ofNat_add]
  have hs11_14 : s11.reg 14#5 = BitVec.ofNat 64 (u64At m a.delta) := by
    rw [hs11_def, cpuStep_it0, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs10_14
  have hs11_13 : s11.reg 13#5 = BitVec.ofNat 64 (u64At m a.index) := by
    rw [hs11_def, cpuStep_it0, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs10_13
  have hs11_1 : s11.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs11_def, cpuStep_it0, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs10_1
  have hs11_2 : s11.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs11_def, cpuStep_it0, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs10_2
  have hs11_pr : ∀ r ∈ lp64dPreservedRegs, s11.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; have ⟨h0, _, _, _, hne15, _, _⟩ := lp64d_preserved_ne hr
    rw [hs11_def, cpuStep_it0, cpuPut_reg_ne _ h0 hne15, cpuAdvance_reg]; exact hs10_pr r hr
  -- Tail Step 1 (step 11): c.slli a3, 3 (tailOff + 2 -> tailOff + 4)
  obtain ⟨m12, hst1, hb12, hv12⟩ := step_it1 a.preset m11 s11 e.base hb11 hv11' hs11_pl hIm0 hs11_pc
  obtain ⟨s12, hs12_def⟩ : ∃ s12, s12 = cpuStep s11 it1 := ⟨_, rfl⟩
  have hv12' : StateAgrees e.canRead m12 s12 := by rw [hs12_def, cpuStep_it1]; exact hv12
  have hs12_pc : s12.pc = e.base + BitVec.ofNat 64 (tailOff a.preset + 4) := by
    rw [hs12_def, cpuStep_it1, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs11_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs12_mem : s12.mem = m := by rw [hs12_def, cpuStep_it1, cpuPut_mem, cpuAdvance_mem, hs11_mem]
  have hs12_pl : CodePlaced a.preset e.base s12.mem := by rw [hs12_mem, ← hs10_mem]; exact hs10_pl
  have hs12_13 : s12.reg 13#5 = BitVec.ofNat 64 (8 * u64At m a.index) := by
    rw [hs12_def, cpuStep_it1, cpuPut_reg_eq _ (by decide), hs11_13, bv64_shl3]
  have hs12_15 : s12.reg 15#5 = BitVec.ofNat 64 (a.state + balancesPartOffset m a) := by
    rw [hs12_def, cpuStep_it1, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs11_15
  have hs12_14 : s12.reg 14#5 = BitVec.ofNat 64 (u64At m a.delta) := by
    rw [hs12_def, cpuStep_it1, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs11_14
  have hs12_1 : s12.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs12_def, cpuStep_it1, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs11_1
  have hs12_2 : s12.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs12_def, cpuStep_it1, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs11_2
  have hs12_pr : ∀ r ∈ lp64dPreservedRegs, s12.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; have ⟨h0, _, hne13, _, _, _, _⟩ := lp64d_preserved_ne hr
    rw [hs12_def, cpuStep_it1, cpuPut_reg_ne _ h0 hne13, cpuAdvance_reg]; exact hs11_pr r hr
  -- Tail Step 2 (step 12): c.add a5, a3 (tailOff + 4 -> tailOff + 6)
  obtain ⟨m13, hst2, hb13, hv13⟩ := step_c_add a.preset m12 s12 e.base (tailOff a.preset + 4)
    (by cases a.preset <;> decide) (by cases a.preset <;> decide)
    0x97b6#16 (th_t04 a.preset) (by decide) 15#5 13#5 it2 rfl (dec_it2 m12 hb12.bare)
    hb12 hv12' hs12_pl hIm0 hs12_pc (fun _ => by cases a.preset <;> decide)
  obtain ⟨s13, hs13_def⟩ : ∃ s13, s13 = cpuStep s12 it2 := ⟨_, rfl⟩
  have hv13' : StateAgrees e.canRead m13 s13 := by rw [hs13_def, cpuStep_it2]; exact hv13
  have hs13_pc : s13.pc = e.base + BitVec.ofNat 64 (tailOff a.preset + 6) := by
    rw [hs13_def, cpuStep_it2, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs12_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs13_mem : s13.mem = m := by rw [hs13_def, cpuStep_it2, cpuPut_mem, cpuAdvance_mem, hs12_mem]
  have hs13_pl : CodePlaced a.preset e.base s13.mem := by rw [hs13_mem, ← hs10_mem]; exact hs10_pl
  have hs13_15 : s13.reg 15#5 = addr (targetBalanceAddr m a) := by
    rw [hs13_def, cpuStep_it2, cpuPut_reg_eq _ (by decide), hs12_15, hs12_13, ← BitVec.ofNat_add]
    rfl
  have hs13_14 : s13.reg 14#5 = BitVec.ofNat 64 (u64At m a.delta) := by
    rw [hs13_def, cpuStep_it2, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs12_14
  have hs13_1 : s13.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs13_def, cpuStep_it2, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs12_1
  have hs13_2 : s13.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs13_def, cpuStep_it2, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs12_2
  have hs13_pr : ∀ r ∈ lp64dPreservedRegs, s13.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; have ⟨h0, _, _, _, hne15, _, _⟩ := lp64d_preserved_ne hr
    rw [hs13_def, cpuStep_it2, cpuPut_reg_ne _ h0 hne15, cpuAdvance_reg]; exact hs12_pr r hr
  -- Tail Step 3 (step 13): ld a6, 0(a5) (tailOff + 6 -> tailOff + 10)
  obtain ⟨m14, hst3, hb14, hv14⟩ := step_load_base a.preset m13 s13 e.base (tailOff a.preset + 6)
    (by cases a.preset <;> decide) (by cases a.preset <;> decide)
    0x0007b803#32 (tw_t06 a.preset) (by decide) 15#5 16#5 (targetBalanceAddr m a)
    it3 rfl (dec_it3 m13 hb13.bare) hb13 hv13' hs13_pl hIm0 hs13_pc
    hs13_15 hbal_fit hbal_al hWinBal hSpanBal
  obtain ⟨s14, hs14_def⟩ : ∃ s14, s14 = cpuStep s13 it3 := ⟨_, rfl⟩
  have hv14' : StateAgrees e.canRead m14 s14 := by rw [hs14_def, cpuStep_it3]; exact hv14
  have hs14_pc : s14.pc = e.base + BitVec.ofNat 64 (tailOff a.preset + 10) := by
    rw [hs14_def, cpuStep_it3, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs13_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs14_mem : s14.mem = m := by rw [hs14_def, cpuStep_it3, cpuPut_mem, cpuAdvance_mem, hs13_mem]
  have hs14_pl : CodePlaced a.preset e.base s14.mem := by rw [hs14_mem, ← hs10_mem]; exact hs10_pl
  have hs14_16 : s14.reg 16#5 = BitVec.ofNat 64 (u64At m (targetBalanceAddr m a)) := by
    rw [hs14_def, cpuStep_it3, cpuPut_reg_eq _ (by decide), hs13_mem, hs13_15]
    exact read64Mem_eq_ofNat_u64At m _ hbal_fit
  have hs14_15 : s14.reg 15#5 = addr (targetBalanceAddr m a) := by
    rw [hs14_def, cpuStep_it3, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs13_15
  have hs14_14 : s14.reg 14#5 = BitVec.ofNat 64 (u64At m a.delta) := by
    rw [hs14_def, cpuStep_it3, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs13_14
  have hs14_1 : s14.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs14_def, cpuStep_it3, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs13_1
  have hs14_2 : s14.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs14_def, cpuStep_it3, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs13_2
  have hs14_pr : ∀ r ∈ lp64dPreservedRegs, s14.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; have ⟨h0, _, _, _, _, hne16, _⟩ := lp64d_preserved_ne hr
    rw [hs14_def, cpuStep_it3, cpuPut_reg_ne _ h0 hne16, cpuAdvance_reg]; exact hs13_pr r hr
  -- Tail Step 4 (step 14): c.add a6, a4 (tailOff + 10 -> tailOff + 12)
  obtain ⟨m15, hst4, hb15, hv15⟩ := step_c_add a.preset m14 s14 e.base (tailOff a.preset + 10)
    (by cases a.preset <;> decide) (by cases a.preset <;> decide)
    0x983a#16 (th_t10 a.preset) (by decide) 16#5 14#5 it4 rfl (dec_it4 m14 hb14.bare)
    hb14 hv14' hs14_pl hIm0 hs14_pc
    (fun hal => by
      have hna : is_aligned_vaddr (.Virtaddr s14.pc) 4 = false := by
        rw [hs14_pc]; exact pc_align4_false hs14_pl.2.1 (by cases a.preset <;> decide) hs14_pl.1 (by cases a.preset <;> decide)
      rw [hna] at hal; cases hal)
  obtain ⟨s15, hs15_def⟩ : ∃ s15, s15 = cpuStep s14 it4 := ⟨_, rfl⟩
  have hv15' : StateAgrees e.canRead m15 s15 := by rw [hs15_def, cpuStep_it4]; exact hv15
  have hs15_pc : s15.pc = e.base + BitVec.ofNat 64 (tailOff a.preset + 12) := by
    rw [hs15_def, cpuStep_it4, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs14_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs15_mem : s15.mem = m := by rw [hs15_def, cpuStep_it4, cpuPut_mem, cpuAdvance_mem, hs14_mem]
  have hs15_pl : CodePlaced a.preset e.base s15.mem := by rw [hs15_mem, ← hs10_mem]; exact hs10_pl
  have hs15_16 : s15.reg 16#5 = BitVec.ofNat 64 (u64At m (targetBalanceAddr m a) + u64At m a.delta) := by
    rw [hs15_def, cpuStep_it4, cpuPut_reg_eq _ (by decide), hs14_16, hs14_14, ← BitVec.ofNat_add]
  have hs15_15 : s15.reg 15#5 = addr (targetBalanceAddr m a) := by
    rw [hs15_def, cpuStep_it4, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs14_15
  have hs15_1 : s15.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs15_def, cpuStep_it4, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs14_1
  have hs15_2 : s15.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs15_def, cpuStep_it4, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs14_2
  have hs15_pr : ∀ r ∈ lp64dPreservedRegs, s15.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; have ⟨h0, _, _, _, _, hne16, _⟩ := lp64d_preserved_ne hr
    rw [hs15_def, cpuStep_it4, cpuPut_reg_ne _ h0 hne16, cpuAdvance_reg]; exact hs14_pr r hr
  -- Tail Step 5 (step 15): sd a6, 0(a5) (tailOff + 12 -> tailOff + 16)
  obtain ⟨m16, hst5, hb16, hv16⟩ := step_it5 a.preset m15 s15 e.base (targetBalanceAddr m a)
    hb15 hv15' hs15_pl hIm0 hs15_pc hs15_15 hbal_fit hbal_al hWinBal
  obtain ⟨s16, hs16_def⟩ : ∃ s16, s16 = cpuStep s15 it5 := ⟨_, rfl⟩
  have hv16' : StateAgrees e.canRead m16 s16 := by rw [hs16_def, cpuStep_it5]; exact hv16
  have hs16_pc : s16.pc = e.base + BitVec.ofNat 64 (tailOff a.preset + 16) := by
    rw [hs16_def, cpuStep_it5]; dsimp only [cpuAdvance]; rw [hs15_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs16_mem : s16.mem =
      store64Mem m (addr (targetBalanceAddr m a))
        (BitVec.ofNat 64 (u64At m (targetBalanceAddr m a) + u64At m a.delta)) := by
    rw [hs16_def, cpuStep_it5]; dsimp only [cpuAdvance]; rw [hs15_mem, hs15_15, hs15_16]
  have hs16_pl : CodePlaced a.preset e.base s16.mem := by
    refine ⟨hs15_pl.1, hs15_pl.2.1, fun i hi => ?_⟩
    rw [hs16_mem]
    have hnw : ¬Within (targetBalanceAddr m a) 8 (e.base + BitVec.ofNat 64 i) := by
      intro hw
      have hiImg : Contract.image e (e.base + BitVec.ofNat 64 i) := by
        change Within e.base.toNat e.textBytes (e.base + BitVec.ofNat 64 i)
        rw [_hText]
        have hno := hs15_pl.1.noWrap
        have hi52 : i < 52 := by cases hpa : a.preset <;> rw [hpa] at hi <;> exact Nat.lt_of_lt_of_le hi (by decide)
        have hi64 : i < 2 ^ 64 := by omega
        have hsum : e.base.toNat + i < 2 ^ 64 := by omega
        unfold Within
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi64, Nat.mod_eq_of_lt hsum]
        omega
      exact hAdm.dataApart _ hw hiImg
    rw [store64Mem_outside m (targetBalanceAddr m a) _ hbal_fit _ hnw]
    rw [← hs15_mem]; exact hs15_pl.2.2 i hi
  have hs16_1 : s16.reg 1#5 = e.cpu.reg 1#5 := by rw [hs16_def, cpuStep_it5]; exact hs15_1
  have hs16_2 : s16.reg 2#5 = e.cpu.reg 2#5 := by rw [hs16_def, cpuStep_it5]; exact hs15_2
  have hs16_pr : ∀ r ∈ lp64dPreservedRegs, s16.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; rw [hs16_def, cpuStep_it5]; exact hs15_pr r hr
  -- Tail Step 6 (step 16): c.li a0, 0 (tailOff + 16 -> tailOff + 18)
  obtain ⟨m17, hst6, hb17, hv17⟩ := step_it6 a.preset m16 s16 e.base hb16 hv16' hs16_pl hIm0 hs16_pc
  obtain ⟨s17, hs17_def⟩ : ∃ s17, s17 = cpuStep s16 it6 := ⟨_, rfl⟩
  have hv17' : StateAgrees e.canRead m17 s17 := by rw [hs17_def, cpuStep_it6]; exact hv17
  have hs17_pc : s17.pc = e.base + BitVec.ofNat 64 (tailOff a.preset + 18) := by
    rw [hs17_def, cpuStep_it6, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs16_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs17_mem : s17.mem = s16.mem := by rw [hs17_def, cpuStep_it6, cpuPut_mem, cpuAdvance_mem]
  have hs17_pl : CodePlaced a.preset e.base s17.mem := by rw [hs17_mem]; exact hs16_pl
  have hs17_10 : s17.reg 10#5 = 0#64 := by rw [hs17_def, cpuStep_it6, cpuPut_reg_eq _ (by decide)]
  have hs17_1 : s17.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs17_def, cpuStep_it6, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs16_1
  have hs17_2 : s17.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs17_def, cpuStep_it6, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs16_2
  have hs17_pr : ∀ r ∈ lp64dPreservedRegs, s17.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; have ⟨h0, hne10, _, _, _, _, _⟩ := lp64d_preserved_ne hr
    rw [hs17_def, cpuStep_it6, cpuPut_reg_ne _ h0 hne10, cpuAdvance_reg]; exact hs16_pr r hr
  -- Tail Step 7 (step 17): c.jr ra
  have hra_even : (s17.reg 1#5).toNat % 2 = 0 := by rw [hs17_1]; exact hAdm.raEven
  obtain ⟨m18, hst7, hb18, hv18⟩ := step_it7 a.preset m17 s17 e.base hb17 hv17' hs17_pl hIm0 hs17_pc hra_even
  obtain ⟨s18, hs18_def⟩ : ∃ s18, s18 = cpuStep s17 it7 := ⟨_, rfl⟩
  have hda_t3 : dataAccessesAt s13 it3 = [⟨false, addr (targetBalanceAddr m a), 8⟩] := by
    simp [dataAccessesAt, it3, hs13_15]
  have hda_t5 : dataAccessesAt s15 it5 = [⟨true, addr (targetBalanceAddr m a), 8⟩] := by
    simp [dataAccessesAt, it5, hs15_15]
  let tailEvs : List Event :=
    [⟨s10.pc, s10.reg 2#5, dataAccessesAt s10 it0, none⟩,
     ⟨s11.pc, s11.reg 2#5, dataAccessesAt s11 it1, none⟩,
     ⟨s12.pc, s12.reg 2#5, dataAccessesAt s12 it2, none⟩,
     ⟨s13.pc, s13.reg 2#5, dataAccessesAt s13 it3, none⟩,
     ⟨s14.pc, s14.reg 2#5, dataAccessesAt s14 it4, none⟩,
     ⟨s15.pc, s15.reg 2#5, dataAccessesAt s15 it5, none⟩,
     ⟨s16.pc, s16.reg 2#5, dataAccessesAt s16 it6, none⟩,
     ⟨s17.pc, s17.reg 2#5, dataAccessesAt s17 it7, none⟩]
  have hv18' : StateAgrees e.canRead m18 s18 := by rw [hs18_def, cpuStep_it7]; exact hv18
  have hTailWalk : SailWalk e.canRead m10 s10 m18 s18 tailEvs :=
    .step rfl hst0 hs11_def hv11'
      (.step rfl hst1 hs12_def hv12'
        (.step rfl hst2 hs13_def hv13'
          (.step rfl hst3 hs14_def hv14'
            (.step rfl hst4 hs15_def hv15'
              (.step rfl hst5 hs16_def hv16'
                (.step rfl hst6 hs17_def hv17'
                  (.last rfl hst7 hs18_def hv18')))))))
  let evs := pfxEvs ++ tailEvs
  have hExec : SailWalk e.canRead e.sail e.cpu m18 s18 evs := hPfxWalk m18 s18 tailEvs hTailWalk
  have hRet : Returned e ⟨m18, s18⟩ := by
    refine ⟨?_, ?_⟩
    · change s18.pc = e.cpu.reg 1#5
      rw [hs18_def, cpuStep_it7]; dsimp only [cpuAdvance]
      rw [hs17_1]; exact mask1_eq_of_even _ hAdm.raEven
    · intro r hr; change s18.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)
      rw [hs18_def, cpuStep_it7]; exact hs17_pr r hr
  have hs18_10 : s18.reg 10#5 = 0#64 := by rw [hs18_def, cpuStep_it7]; exact hs17_10
  have hs18_mem : s18.mem =
      store64Mem m (addr (targetBalanceAddr m a))
        (BitVec.ofNat 64 (u64At m (targetBalanceAddr m a) + u64At m a.delta)) := by
    rw [hs18_def, cpuStep_it7]; dsimp only [cpuAdvance]; rw [hs17_mem, hs16_mem]
  have hReadsEq : (Contract.project e s18 evs).reads = expectedReads e m a := by
    change Contract.dataBytes e false (pfxEvs ++ tailEvs) = expectedReads e m a
    rw [dataBytes_append, hpfxRd, dataBytes_eq_filter]
    simp [tailEvs, hs13_15, dataAccessesAt, DataAccess.addresses, List.append_assoc, expectedReads]
  have hWritesEq : (Contract.project e s18 evs).writes = expectedWrites e m a := by
    change Contract.dataBytes e true (pfxEvs ++ tailEvs) = expectedWrites e m a
    rw [dataBytes_append, hpfxWr, List.nil_append, dataBytes_eq_filter]
    simp [tailEvs, hs15_15, dataAccessesAt, DataAccess.addresses, expectedWrites]
  have hCallsEq : (Contract.project e s18 evs).calls = [] := by
    change Contract.calls e (pfxEvs ++ tailEvs) = []
    rw [calls_append, hpfxCl]; simp [Contract.calls, tailEvs]
  have hStackEq : (Contract.project e s18 evs).stack = 0 := by
    apply stackUse_eq_zero_of_sp
    intro ev hev
    dsimp only [evs] at hev
    rcases List.mem_append.mp hev with hmp | hmt
    · exact hpfxSp ev hmp
    · simp only [tailEvs, List.mem_cons, List.not_mem_nil, or_false] at hmt
      rcases hmt with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact hs10_2 | exact hs11_2 | exact hs12_2 | exact hs13_2 |
          exact hs14_2 | exact hs15_2 | exact hs16_2 | exact hs17_2
  have hLenEq : (Contract.project e s18 evs).steps = stepBound m a := by
    change (pfxEvs ++ tailEvs).length = stepBound m a
    rw [List.length_append, hpfxLen]; rfl
  refine ⟨m18, s18, evs, hExec, ?_, hRet, hReadsEq, hWritesEq, hCallsEq, rfl, hLenEq⟩
  refine
    { result := ?_
      writes := fun p hp => by
        rw [hWritesEq] at hp
        simp only [expectedWrites, List.mem_filter, List.mem_map, List.mem_range] at hp
        rcases hp with ⟨⟨j, hj, rfl⟩, _⟩
        exact Or.inl (within_of_add hbal_fit hj)
      reads := fun p hp => by
        rw [hReadsEq] at hp
        simp only [expectedReads, List.mem_filter, List.mem_append, List.mem_map, List.mem_range] at hp
        rcases hp with ⟨(((⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩, _⟩
        · exact Or.inl (Or.inr (Or.inr (Or.inl (within_of_add hEntCopy.2.2.2.2.2.2.1 hj))))
        · exact Or.inl (Or.inr (Or.inr (Or.inr (within_of_add hEntCopy.2.2.2.2.2.2.2.2.2.1 hj))))
        · exact Or.inl (Or.inl (within_of_le_add (by omega)
            (by have := balancesOffset_fits a.preset; omega) hst_fit hj))
        · exact Or.inl (Or.inl (within_of_le_add (by omega)
            (by have := balancesOffset_fits a.preset; omega) hst_fit hj))
        · refine Or.inl (Or.inr (Or.inl ?_))
          rcases hEntCopy with ⟨_, _, _, _, _, _, _, hidx, _⟩
          have hlt : targetBalanceAddr m a + j < 2 ^ 64 := by unfold Fits at hbal_fit; omega
          rw [addr_add_nat (targetBalanceAddr m a) j hlt]
          unfold Within targetBalanceAddr balanceAddr at *
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega
      unchanged := fun p hnw _ _ => by
        change s18.mem p = m p
        rw [hs18_mem, store64Mem_outside m (targetBalanceAddr m a) _ hbal_fit p hnw]
      rollback := fun hne => False.elim (hne (by change (s18.reg 10#5).toNat = 0; rw [hs18_10]; rfl))
      noFailedEffects := fun hne => False.elim (hne (by change (s18.reg 10#5).toNat = 0; rw [hs18_10]; rfl))
      calls := fun c hc => by rw [hCallsEq] at hc; cases hc
      stack := by rw [hStackEq]; exact Nat.zero_le _
      steps := by rw [hLenEq]; exact Nat.le_refl _
      effects := rfl }
  · refine ⟨by change (s18.reg 10#5).toNat = Status.OK; rw [hs18_10]; rfl, ?_, ?_⟩
    · obtain ⟨s', hexp, hsz', hval⟩ := expectedState_ok hEntCopy.2.2.2.2.2.2.2.1 hnoOv
      refine ⟨s', hexp, hsz', fun i hi => ?_⟩
      have hfit_i : Fits (balanceAddr m a i) 8 := by
        have := hEntCopy.2.2.2.2.1
        have hbc : i < balancesCount m a := hsz' ▸ hi
        unfold Fits balanceAddr at *; omega
      rw [hval i hi]
      by_cases heq : i = u64At m a.index
      · subst heq
        simp only [↓reduceIte]
        refine ⟨hnoOv, ?_⟩
        change u64At s18.mem (targetBalanceAddr m a) = u64At m (targetBalanceAddr m a) + u64At m a.delta
        rw [hs18_mem, u64At_store64Mem m _ _ hbal_fit, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnoOv]
      · simp only [heq, ↓reduceIte]
        have hlt_bal : u64At m (balanceAddr m a i) < 2 ^ 64 := IncreaseBalance.u64At_lt m _
        refine ⟨hlt_bal, ?_⟩
        apply u64At_eq_of_agree
        intro j hj
        have hnw : ¬Within (targetBalanceAddr m a) 8 (addr (balanceAddr m a i + j)) := by
          apply target_apart_other_balance hEntCopy heq
          have hlt2 : balanceAddr m a i + j < 2 ^ 64 := by unfold Fits at hfit_i; omega
          unfold Within; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt2]; omega
        change s18.mem (addr (balanceAddr m a i + j)) = m (addr (balanceAddr m a i + j))
        rw [hs18_mem, store64Mem_outside m (targetBalanceAddr m a) _ hbal_fit _ hnw]
    · intro i hi
      have hnw : ¬Within (targetBalanceAddr m a) 8 (addr (a.state + i)) := by
        intro hw
        apply target_apart_fixed hEntCopy hw
        have hlt2 : a.state + i < 2 ^ 64 := by unfold Fits at hst_fit; omega
        unfold Within; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt2]; omega
      change s18.mem (addr (a.state + i)) = m (addr (a.state + i))
      rw [hs18_mem, store64Mem_outside m (targetBalanceAddr m a) _ hbal_fit _ hnw]

/-! ## Top-Level Theorems (`equal`, `publicTrace`, `nonVacuity`) -/

theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a hent ⟨hImg, hAdm⟩
  obtain ⟨mf, f, evs, hExec, hGuar, hRet, _⟩ := eval_fn e m a hent hImg hAdm
  refine ⟨⟨⟨mf, f⟩, Contract.project e f evs, ⟨evs, hImg.2.2.2.2.2.2 ▸ hExec, rfl⟩⟩, ?_⟩
  rintro ⟨mf', f'⟩ run ⟨evs', hExec', rfl⟩
  rw [show e.execRun = SailWalk e.canRead from hImg.2.2.2.2.2.2] at hExec'
  obtain ⟨rfl, rfl, rfl⟩ := SailWalk.unique hExec hExec'
  exact ⟨hGuar, hRet⟩

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2 ⟨hImg1, hAdm1⟩ ⟨hImg2, hAdm2⟩ hpub hsame hex1 hex2
  obtain ⟨mf1, f1', evs1', hEx1', _, _, hrds1, hwrs1, hcls1, heff1, hstp1⟩ :=
    eval_fn e₁ m₁ a hent1 hImg1 hAdm1
  obtain ⟨mf2, f2', evs2', hEx2', _, _, hrds2, hwrs2, hcls2, heff2, hstp2⟩ :=
    eval_fn e₂ m₂ a hent2 hImg2 hAdm2
  rcases hex1 with ⟨evs1, hEx1, rfl⟩
  rcases hex2 with ⟨evs2, hEx2, rfl⟩
  rw [show e₁.execRun = SailWalk e₁.canRead from hImg1.2.2.2.2.2.2] at hEx1
  rw [show e₂.execRun = SailWalk e₂.canRead from hImg2.2.2.2.2.2.2] at hEx2
  obtain ⟨rfl, rfl, rfl⟩ := SailWalk.unique hEx1' hEx1
  obtain ⟨rfl, rfl, rfl⟩ := SailWalk.unique hEx2' hEx2
  have hidx_eq : u64At m₁ a.index = u64At m₂ a.index := by
    apply u64At_eq_of_agree
    intro j hj
    have hw := within_of_add hent1.2.2.2.2.2.2.1 hj
    rw [addr_add_nat a.index j (by have := hent1.2.2.2.2.2.2.1; unfold Fits at this; omega)] at hw
    exact hsame _ (Or.inr (Or.inr (Or.inl hw))) (by dsimp [spec]; exact not_false)
  have hbo_eq : balancesPartOffset m₁ a = balancesPartOffset m₂ a := by
    apply u64At_eq_of_agree
    intro j hj
    have hbf := balancesOffset_fits a.preset
    have hwin := within_of_le_add (a := a.state) (n := beaconStateMinBytes a.preset)
      (b := a.state + balancesOffset a.preset) (k := 8) (by omega) (by omega) hent1.2.1 hj
    rw [addr_add_nat (a.state + balancesOffset a.preset) j (by have := hent1.2.1; unfold Fits at *; omega)] at hwin
    exact hsame _ (Or.inl hwin) (by dsimp [spec]; exact not_false)
  have htgt_eq : targetBalanceAddr m₁ a = targetBalanceAddr m₂ a := by
    simp only [targetBalanceAddr, balanceAddr, hidx_eq, hbo_eq]
  have hpf := pubFilter_eq hpub
  refine ⟨?_, ?_, hcls1.trans hcls2.symm, heff1.trans heff2.symm, hstp1.trans hstp2.symm⟩
  · rw [hrds1, hrds2]; simp only [expectedReads, htgt_eq, hpf]
  · rw [hwrs1, hwrs2]; simp only [expectedWrites, htgt_eq, hpf]

namespace Witness

private def wBase : Addr := 0x80001000#64
private def wSp   : Addr := 0x80008000#64
private def wArgs : Args := ⟨.minimal, 0x80010000, 0x80020000, 0x80030000⟩

private def wCanRead : Addr → Nat → Bool
  | p, 1 =>
      (0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001030) ||
      (0x80010000 ≤ p.toNat ∧ p.toNat < 0x80012008) ||
      (0x80020000 ≤ p.toNat ∧ p.toNat < 0x80020008) ||
      (0x80030000 ≤ p.toNat ∧ p.toNat < 0x80030008)
  | _, _ => false

private def wCanWrite : Addr → Nat → Bool
  | p, 1 => (0x80012000 ≤ p.toNat ∧ p.toNat < 0x80012008)
  | _, _ => false

private def wRefMem : Lantern.Reference.Memory := fun p =>
  if _h : 0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001030 then
    rawByte .minimal (p.toNat - 0x80001000)
  else if p = 0x80011139#64 then 0x20#8
  else if p = 0x80011140#64 then 0x01#8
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
  ((insertZeros (insertZeros (insertZeros (insertCode {} 0x80001000 48)
    0x80010000 0x2008) 0x80020000 8) 0x80030000 8).insert
    0x80011139 0x20#8).insert 0x80011140 0x01#8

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
      have hbeq : ((base + n == k) = true) := beq_iff_eq.mpr hk
      simp [hbeq, h1, h2]
    · have hiff : (base ≤ k ∧ k < base + (n + 1)) ↔ (base ≤ k ∧ k < base + n) := by omega
      have hbeq : ¬((base + n == k) = true) := by simp [beq_iff_eq, hk]
      simp [hbeq, hiff]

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
      have hbeq : ((base + n == k) = true) := beq_iff_eq.mpr hk
      simp [hbeq, h1]
    · have hiff : (base ≤ k ∧ k < base + (n + 1)) ↔ (base ≤ k ∧ k < base + n) := by omega
      have hbeq : ¬((base + n == k) = true) := by simp [beq_iff_eq, hk]
      simp [hbeq, hiff]

private theorem wInitMem_get (p : Addr) (hp : wCanRead p 1 = true) :
    wInitMem.get? p.toNat = some (wRefMem p) := by
  change wInitMem[p.toNat]? = some (wRefMem p)
  simp only [wInitMem, Std.ExtHashMap.getElem?_insert, insertZeros_get, insertCode_get]
  simp only [wCanRead, Bool.or_eq_true, decide_eq_true_eq] at hp
  by_cases h40 : p = 0x80011140#64
  · subst h40; simp [wRefMem]
  · have h40ne : (0x80011140 : Nat) ≠ p.toNat := by
      intro heq; apply h40; apply BitVec.eq_of_toNat_eq; exact heq.symm
    have h40b : (0x80011140 == p.toNat) = false := beq_false_of_ne h40ne
    by_cases h39 : p = 0x80011139#64
    · subst h39; simp [wRefMem]
    · have h39ne : (0x80011139 : Nat) ≠ p.toNat := by
        intro heq; apply h39; apply BitVec.eq_of_toNat_eq; exact heq.symm
      have h39b : (0x80011139 == p.toNat) = false := beq_false_of_ne h39ne
      rcases hp with ((hCode | hState) | hIdx) | hDlt
      · have h0 : 0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 48 := hCode
        have h1 : ¬(0x80010000 ≤ p.toNat ∧ p.toNat < 0x80010000 + 0x2008) := by omega
        have h2 : ¬(0x80020000 ≤ p.toNat ∧ p.toNat < 0x80020000 + 8) := by omega
        have h3 : ¬(0x80030000 ≤ p.toNat ∧ p.toNat < 0x80030000 + 8) := by omega
        simp only [h40b, h39b, Bool.false_eq_true, ↓reduceIte, h3, h2, h1, h0, and_self]
        dsimp only [wRefMem]
        simp only [hCode.1, hCode.2, and_self, ↓reduceDIte]
      · have h1 : 0x80010000 ≤ p.toNat ∧ p.toNat < 0x80010000 + 0x2008 := hState
        have h2 : ¬(0x80020000 ≤ p.toNat ∧ p.toNat < 0x80020000 + 8) := by omega
        have h3 : ¬(0x80030000 ≤ p.toNat ∧ p.toNat < 0x80030000 + 8) := by omega
        simp only [h40b, h39b, Bool.false_eq_true, ↓reduceIte, h3, h2, h1, and_self]
        dsimp only [wRefMem]
        simp only [show ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001030) by omega,
          h39, h40, ↓reduceDIte, ↓reduceIte]
      · have h2 : 0x80020000 ≤ p.toNat ∧ p.toNat < 0x80020000 + 8 := hIdx
        have h3 : ¬(0x80030000 ≤ p.toNat ∧ p.toNat < 0x80030000 + 8) := by omega
        simp only [h40b, h39b, Bool.false_eq_true, ↓reduceIte, h3, h2, and_self]
        dsimp only [wRefMem]
        simp only [show ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001030) by omega,
          h39, h40, ↓reduceDIte, ↓reduceIte]
      · have h3 : 0x80030000 ≤ p.toNat ∧ p.toNat < 0x80030000 + 8 := hDlt
        simp only [h40b, h39b, Bool.false_eq_true, ↓reduceIte, h3, and_self]
        dsimp only [wRefMem]
        simp only [show ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001030) by omega,
          h39, h40, ↓reduceDIte, ↓reduceIte]

private def wRegs : Reg → Addr
  | 1#5  => 0x80002000#64
  | 2#5  => wSp
  | 10#5 => addr wArgs.state
  | 11#5 => addr wArgs.index
  | 12#5 => addr wArgs.delta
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
    textBytes := 48
    entryOffset := 0
    bound := 0
    calleeName := fun _ => ""
    view := StateAgrees wCanRead wSail wCpu
    board := ScalarBoard wSail ∧ ∀ q, wCanRead q 1 = true → RAMWindow q 1
    placed := CodePlaced .minimal wBase wCpu.mem
    imageRead := ∀ q, Within wBase.toNat (presetTextBytes .minimal) q → wCanRead q 1 = true
    canRead := wCanRead
    canWrite := wCanWrite
    execRun := SailWalk wCanRead }

end Witness

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  have hbo : balancesPartOffset Witness.wRefMem Witness.wArgs = 0x2000 := by
    simp [balancesPartOffset, balancesOffset, u64At, readLE, byteAt, addr, Lantern.Reference.addr,
      Witness.wArgs, Witness.wRefMem]; decide
  have hcnt : balancesCount Witness.wRefMem Witness.wArgs = 1 := by
    simp [balancesCount, balancesOffset, u64At, readLE, byteAt, addr, Lantern.Reference.addr,
      Witness.wArgs, Witness.wRefMem]; decide
  have hidx : u64At Witness.wRefMem Witness.wArgs.index = 0 := by
    simp [u64At, readLE, byteAt, addr, Lantern.Reference.addr, Witness.wArgs, Witness.wRefMem]
  have hdlt : u64At Witness.wRefMem Witness.wArgs.delta = 0 := by
    simp [u64At, readLE, byteAt, addr, Lantern.Reference.addr, Witness.wArgs, Witness.wRefMem]
  have hbal0 : u64At Witness.wRefMem (targetBalanceAddr Witness.wRefMem Witness.wArgs) = 0 := by
    unfold targetBalanceAddr balanceAddr
    rw [hbo, hidx]
    simp [u64At, readLE, byteAt, addr, Lantern.Reference.addr, Witness.wArgs, Witness.wRefMem]
  refine ⟨Witness.wEnv, Witness.wRefMem, Witness.wArgs, ?_, ?_⟩
  · refine ⟨by decide, by unfold Fits Witness.wArgs beaconStateMinBytes; decide,
      by rw [hbo], by rw [hbo]; unfold Witness.wArgs beaconStateMinBytes; decide,
      by rw [hbo, hcnt]; unfold Fits Witness.wArgs; decide,
      by decide, by unfold Fits Witness.wArgs; decide,
      by rw [hidx, hcnt]; omega,
      by decide, by unfold Fits Witness.wArgs; decide,
      Or.inl (by rw [hbo, hcnt]; unfold Witness.wArgs; decide),
      Or.inl (by rw [hbo, hcnt]; unfold Witness.wArgs; decide),
      by rw [hbal0, hdlt]; decide⟩
  · refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
    refine
      { board := ⟨Witness.wSail_board, fun q hq => by
          simp only [Witness.wCanRead, Bool.or_eq_true, decide_eq_true_eq] at hq
          unfold RAMWindow; omega⟩
        view := ⟨Witness.wSail_regs, Witness.wInitMem_get⟩
        placed := ⟨⟨by decide, by decide⟩, by decide, fun i hi => by
          change Witness.wRefMem (Witness.wBase + BitVec.ofNat 64 i) = rawByte .minimal i
          have hhi : i < 48 := hi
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
          simp only [Within, Witness.wBase, presetTextBytes,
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
          | n + 3 => exfalso; revert hi; simp [argsList, IncreaseBalance.argsList]
        argFit := fun x hx => by
          simp only [argsList, IncreaseBalance.argsList, Witness.wArgs,
            List.mem_cons, List.not_mem_nil, or_false] at hx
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
          change Within (targetBalanceAddr Witness.wRefMem Witness.wArgs) 8 p at hw
          rw [targetBalanceAddr, balanceAddr, hbo, hidx] at hw
          simp only [Within, Witness.wArgs, Contract.image, Witness.wEnv, Witness.wBase,
            show (0x80001000#64 : Addr).toNat = 0x80001000 from by decide] at hw hi
          omega
        stackPerm := fun p hp => by
          simp only [Contract.stack, Witness.wEnv, Witness.wCpu, Witness.wRegs, CPU.reg,
            Witness.wSp] at hp
          omega
        readPerm := fun p hp => by
          change Witness.wCanRead p 1 = true
          simp only [Witness.wCanRead, Bool.or_eq_true, decide_eq_true_eq]
          rcases hp with h | h | h | h
          · simp only [Within, Witness.wArgs, beaconStateMinBytes] at h; omega
          · rw [hbo, hcnt] at h; simp only [Within, Witness.wArgs] at h; omega
          · simp only [Within, Witness.wArgs] at h; omega
          · simp only [Within, Witness.wArgs] at h; omega
        writePerm := fun p hw => by
          change Within (targetBalanceAddr Witness.wRefMem Witness.wArgs) 8 p at hw
          rw [targetBalanceAddr, balanceAddr, hbo, hidx] at hw
          simp only [Within, Witness.wArgs] at hw
          change Witness.wCanRead p 1 = true ∧ Witness.wCanWrite p 1 = true
          simp only [Witness.wCanRead, Witness.wCanWrite, Bool.or_eq_true, decide_eq_true_eq]
          omega }

end Lantern.RISCV64.lantern_increase_balance
