import LanternReference.GetSetBitCount
import LanternModels.RISCV64
import LanternModels.RISCV64.lantern_get_set_bit_countImage
import LanternProofs.RISCV64.Contract
import LanternProofs.RISCV64.Helpers
import LanternProofs.RISCV64.SailDataHelpers

/-!
Formal verification of `lantern_get_set_bit_count` on RISC-V (`RV64GC`, LP64D)
across forks `phase0`..`gloas` and presets `mainnet`/`minimal` over the pinned
`LeanRV64D` Sail model, covering all 7 guarantee groups of `ARCHITECTURE.md` §8.

Linked code image (`bytes0`, 42 bytes, 2 relocations resolved):
- `0x00` (2B): `0x618c`     — `c.ld a1, 0(a1)`
- `0x02` (2B): `0x4681`     — `c.li a3, 0`
- `0x04` (2B): `0x4701`     — `c.li a4, 0`
- `0x06` (4B): `0x00b77f63` — `bgeu a4, a1, +30` (`R_RISCV_BRANCH` -> `0x24`)
- `0x0a` (4B): `0x00375793` — `srli a5, a4, 3`
- `0x0e` (2B): `0x97aa`     — `c.add a5, a0`
- `0x10` (4B): `0x0007c783` — `lbu a5, 0(a5)`
- `0x14` (4B): `0x00777813` — `andi a6, a4, 7`
- `0x18` (4B): `0x0107d7b3` — `srl a5, a5, a6`
- `0x1c` (2B): `0x8b85`     — `c.andi a5, 1`
- `0x1e` (2B): `0x96be`     — `c.add a3, a5`
- `0x20` (2B): `0x0705`     — `c.addi a4, 1`
- `0x22` (2B): `0xb7d5`     — `c.j -28` (`R_RISCV_RVC_BRANCH` -> `0x06`)
- `0x24` (2B): `0xe214`     — `c.sd a3, 0(a2)`
- `0x26` (2B): `0x4501`     — `c.li a0, 0`
- `0x28` (2B): `0x8082`     — `c.jr ra`
-/
noncomputable section

namespace Lantern.RISCV64.lantern_get_set_bit_count

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models.RISCV64
open Lantern.Models.RISCV64.lantern_get_set_bit_count
open Lantern.Reference
open Lantern.Reference.GetSetBitCount
open Lantern.Contract
open Lantern.Proofs.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem

abbrev spec := Lantern.Reference.GetSetBitCount.spec

abbrev argsList := Lantern.Reference.GetSetBitCount.argsList

def stepBound (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  10 * u64At m a.length + 7

private theorem bytes0_size : bytes0.size = 42 := by decide

def linkedByte (i : Nat) : BitVec 8 :=
  let raw : UInt8 := if h : i < bytes0.size then bytes0[i] else 0
  let patched : UInt8 :=
    if relocations0 =
        [⟨0x6, ".local+0x24", "R_RISCV_BRANCH"⟩,
         ⟨0x22, ".local+0x6", "R_RISCV_RVC_BRANCH"⟩] then
      if i = 0x7 then 0x7f
      else if i = 0x22 then 0xd5
      else if i = 0x23 then 0xb7
      else raw
    else
      raw
  BitVec.ofNat 8 patched.toNat

private theorem linkedByte_val_0  : linkedByte 0  = 0x8c#8 := by decide
private theorem linkedByte_val_1  : linkedByte 1  = 0x61#8 := by decide
private theorem linkedByte_val_2  : linkedByte 2  = 0x81#8 := by decide
private theorem linkedByte_val_3  : linkedByte 3  = 0x46#8 := by decide
private theorem linkedByte_val_4  : linkedByte 4  = 0x01#8 := by decide
private theorem linkedByte_val_5  : linkedByte 5  = 0x47#8 := by decide
private theorem linkedByte_val_6  : linkedByte 6  = 0x63#8 := by decide
private theorem linkedByte_val_7  : linkedByte 7  = 0x7f#8 := by decide
private theorem linkedByte_val_8  : linkedByte 8  = 0xb7#8 := by decide
private theorem linkedByte_val_9  : linkedByte 9  = 0x00#8 := by decide
private theorem linkedByte_val_10 : linkedByte 10 = 0x93#8 := by decide
private theorem linkedByte_val_11 : linkedByte 11 = 0x57#8 := by decide
private theorem linkedByte_val_12 : linkedByte 12 = 0x37#8 := by decide
private theorem linkedByte_val_13 : linkedByte 13 = 0x00#8 := by decide
private theorem linkedByte_val_14 : linkedByte 14 = 0xaa#8 := by decide
private theorem linkedByte_val_15 : linkedByte 15 = 0x97#8 := by decide
private theorem linkedByte_val_16 : linkedByte 16 = 0x83#8 := by decide
private theorem linkedByte_val_17 : linkedByte 17 = 0xc7#8 := by decide
private theorem linkedByte_val_18 : linkedByte 18 = 0x07#8 := by decide
private theorem linkedByte_val_19 : linkedByte 19 = 0x00#8 := by decide
private theorem linkedByte_val_20 : linkedByte 20 = 0x13#8 := by decide
private theorem linkedByte_val_21 : linkedByte 21 = 0x78#8 := by decide
private theorem linkedByte_val_22 : linkedByte 22 = 0x77#8 := by decide
private theorem linkedByte_val_23 : linkedByte 23 = 0x00#8 := by decide
private theorem linkedByte_val_24 : linkedByte 24 = 0xb3#8 := by decide
private theorem linkedByte_val_25 : linkedByte 25 = 0xd7#8 := by decide
private theorem linkedByte_val_26 : linkedByte 26 = 0x07#8 := by decide
private theorem linkedByte_val_27 : linkedByte 27 = 0x01#8 := by decide
private theorem linkedByte_val_28 : linkedByte 28 = 0x85#8 := by decide
private theorem linkedByte_val_29 : linkedByte 29 = 0x8b#8 := by decide
private theorem linkedByte_val_30 : linkedByte 30 = 0xbe#8 := by decide
private theorem linkedByte_val_31 : linkedByte 31 = 0x96#8 := by decide
private theorem linkedByte_val_32 : linkedByte 32 = 0x05#8 := by decide
private theorem linkedByte_val_33 : linkedByte 33 = 0x07#8 := by decide
private theorem linkedByte_val_34 : linkedByte 34 = 0xd5#8 := by decide
private theorem linkedByte_val_35 : linkedByte 35 = 0xb7#8 := by decide
private theorem linkedByte_val_36 : linkedByte 36 = 0x14#8 := by decide
private theorem linkedByte_val_37 : linkedByte 37 = 0xe2#8 := by decide
private theorem linkedByte_val_38 : linkedByte 38 = 0x01#8 := by decide
private theorem linkedByte_val_39 : linkedByte 39 = 0x45#8 := by decide
private theorem linkedByte_val_40 : linkedByte 40 = 0x82#8 := by decide
private theorem linkedByte_val_41 : linkedByte 41 = 0x80#8 := by decide

private abbrev i0  : instruction := .Make_instruction_C (.C_LD (0#5, .Cregidx 3#3, .Cregidx 3#3))
private abbrev i1  : instruction := .Make_instruction_C (.C_LI (0#6, .Regidx 13#5))
private abbrev i2  : instruction := .Make_instruction_C (.C_LI (0#6, .Regidx 14#5))
private abbrev i3  : instruction := .Make_instruction_B (.BTYPE (30#13, .Regidx 11#5, .Regidx 14#5, .BGEU))
private abbrev i4  : instruction := .Make_instruction_S (.SHIFTIOP (3#6, .Regidx 14#5, .Regidx 15#5, .SRLI))
private abbrev i5  : instruction := .Make_instruction_C (.C_ADD (.Regidx 15#5, .Regidx 10#5))
private abbrev i6  : instruction := .Make_instruction_L (.LOAD (0#12, .Regidx 15#5, .Regidx 15#5, true, 1))
private abbrev i7  : instruction := .Make_instruction_I (.ITYPE (7#12, .Regidx 14#5, .Regidx 16#5, .ANDI))
private abbrev i8  : instruction := .Make_instruction_R (.RTYPE (.Regidx 16#5, .Regidx 15#5, .Regidx 15#5, .SRL))
private abbrev i9  : instruction := .Make_instruction_C (.C_ANDI (1#6, .Cregidx 7#3))
private abbrev i10 : instruction := .Make_instruction_C (.C_ADD (.Regidx 13#5, .Regidx 15#5))
private abbrev i11 : instruction := .Make_instruction_C (.C_ADDI (1#6, .Regidx 14#5))
private abbrev i12 : instruction := .Make_instruction_C (.C_J 0x7f2#11)
private abbrev i13 : instruction := .Make_instruction_C (.C_SD (0#5, .Cregidx 4#3, .Cregidx 5#3))
private abbrev i14 : instruction := .Make_instruction_C (.C_LI (0#6, .Regidx 10#5))
private abbrev i15 : instruction := .Make_instruction_C (.C_JR (.Regidx 1#5))

abbrev Board (_base : Addr) (m : SailMachine) : Prop :=
  ScalarBoard m

def Loaded (base : Addr) (s : CPU) : Prop :=
  RAMWindow base (bytes0.size + 2) ∧ base.toNat % 4 = 0 ∧
  ∀ i < bytes0.size, s.mem (base + BitVec.ofNat 64 i) = linkedByte i

def instRet (ins : instruction) : Bool :=
  isRetIns ins

def dataAccessesAt (s : CPU) : instruction → List DataAccess
  | .Make_instruction_C (.C_LD (0#5, .Cregidx 3#3, .Cregidx 3#3)) =>
      [⟨false, s.reg 11#5, 8⟩]
  | .Make_instruction_L (.LOAD (0#12, .Regidx 15#5, .Regidx 15#5, true, 1)) =>
      [⟨false, s.reg 15#5, 1⟩]
  | .Make_instruction_C (.C_SD (0#5, .Cregidx 4#3, .Cregidx 5#3)) =>
      [⟨true, s.reg 12#5, 8⟩]
  | _ => []

def cpuStep (s : CPU) : instruction → CPU
  | .Make_instruction_C (.C_LD (0#5, .Cregidx 3#3, .Cregidx 3#3)) =>
      writeRegCpu (cpuAdvance s 2) 11#5 (read64Mem s.mem (s.reg 11#5))
  | .Make_instruction_C (.C_LI (0#6, .Regidx 13#5)) =>
      writeRegCpu (cpuAdvance s 2) 13#5 0#64
  | .Make_instruction_C (.C_LI (0#6, .Regidx 14#5)) =>
      writeRegCpu (cpuAdvance s 2) 14#5 0#64
  | .Make_instruction_B (.BTYPE (30#13, .Regidx 11#5, .Regidx 14#5, .BGEU)) =>
      { s with pc := if (s.reg 11#5).toNat ≤ (s.reg 14#5).toNat then s.pc + 30#64 else s.pc + 4#64 }
  | .Make_instruction_S (.SHIFTIOP (3#6, .Regidx 14#5, .Regidx 15#5, .SRLI)) =>
      writeRegCpu (cpuAdvance s 4) 15#5 (s.reg 14#5 >>> 3)
  | .Make_instruction_C (.C_ADD (.Regidx 15#5, .Regidx 10#5)) =>
      writeRegCpu (cpuAdvance s 2) 15#5 (s.reg 15#5 + s.reg 10#5)
  | .Make_instruction_L (.LOAD (0#12, .Regidx 15#5, .Regidx 15#5, true, 1)) =>
      writeRegCpu (cpuAdvance s 4) 15#5 ((s.mem (s.reg 15#5)).zeroExtend 64)
  | .Make_instruction_I (.ITYPE (7#12, .Regidx 14#5, .Regidx 16#5, .ANDI)) =>
      writeRegCpu (cpuAdvance s 4) 16#5 (s.reg 14#5 &&& 7#64)
  | .Make_instruction_R (.RTYPE (.Regidx 16#5, .Regidx 15#5, .Regidx 15#5, .SRL)) =>
      writeRegCpu (cpuAdvance s 4) 15#5 (s.reg 15#5 >>> ((s.reg 16#5).setWidth 6).toNat)
  | .Make_instruction_C (.C_ANDI (1#6, .Cregidx 7#3)) =>
      writeRegCpu (cpuAdvance s 2) 15#5 (s.reg 15#5 &&& 1#64)
  | .Make_instruction_C (.C_ADD (.Regidx 13#5, .Regidx 15#5)) =>
      writeRegCpu (cpuAdvance s 2) 13#5 (s.reg 13#5 + s.reg 15#5)
  | .Make_instruction_C (.C_ADDI (1#6, .Regidx 14#5)) =>
      writeRegCpu (cpuAdvance s 2) 14#5 (s.reg 14#5 + 1#64)
  | .Make_instruction_C (.C_J 0x7f2#11) =>
      { s with pc := s.pc + (-28#21 : BitVec 21).signExtend 64 }
  | .Make_instruction_C (.C_SD (0#5, .Cregidx 4#3, .Cregidx 5#3)) =>
      { cpuAdvance s 2 with mem := store64Mem s.mem (s.reg 12#5) (s.reg 13#5) }
  | .Make_instruction_C (.C_LI (0#6, .Regidx 10#5)) =>
      writeRegCpu (cpuAdvance s 2) 10#5 0#64
  | .Make_instruction_C (.C_JR (.Regidx 1#5)) =>
      { s with pc := s.reg 1#5 }
  | _ => s

private theorem cpuStep_i0 (s : CPU) :
    cpuStep s i0 = writeRegCpu (cpuAdvance s 2) 11#5 (read64Mem s.mem (s.reg 11#5)) := rfl
private theorem cpuStep_i1 (s : CPU) :
    cpuStep s i1 = writeRegCpu (cpuAdvance s 2) 13#5 0#64 := rfl
private theorem cpuStep_i2 (s : CPU) :
    cpuStep s i2 = writeRegCpu (cpuAdvance s 2) 14#5 0#64 := rfl
private theorem cpuStep_i3 (s : CPU) :
    cpuStep s i3 =
      { s with pc := if (s.reg 11#5).toNat ≤ (s.reg 14#5).toNat then s.pc + 30#64 else s.pc + 4#64 } := rfl
private theorem cpuStep_i4 (s : CPU) :
    cpuStep s i4 = writeRegCpu (cpuAdvance s 4) 15#5 (s.reg 14#5 >>> 3) := rfl
private theorem cpuStep_i5 (s : CPU) :
    cpuStep s i5 = writeRegCpu (cpuAdvance s 2) 15#5 (s.reg 15#5 + s.reg 10#5) := rfl
private theorem cpuStep_i6 (s : CPU) :
    cpuStep s i6 = writeRegCpu (cpuAdvance s 4) 15#5 ((s.mem (s.reg 15#5)).zeroExtend 64) := rfl
private theorem cpuStep_i7 (s : CPU) :
    cpuStep s i7 = writeRegCpu (cpuAdvance s 4) 16#5 (s.reg 14#5 &&& 7#64) := rfl
private theorem cpuStep_i8 (s : CPU) :
    cpuStep s i8 = writeRegCpu (cpuAdvance s 4) 15#5 (s.reg 15#5 >>> ((s.reg 16#5).setWidth 6).toNat) := rfl
private theorem cpuStep_i9 (s : CPU) :
    cpuStep s i9 = writeRegCpu (cpuAdvance s 2) 15#5 (s.reg 15#5 &&& 1#64) := rfl
private theorem cpuStep_i10 (s : CPU) :
    cpuStep s i10 = writeRegCpu (cpuAdvance s 2) 13#5 (s.reg 13#5 + s.reg 15#5) := rfl
private theorem cpuStep_i11 (s : CPU) :
    cpuStep s i11 = writeRegCpu (cpuAdvance s 2) 14#5 (s.reg 14#5 + 1#64) := rfl
private theorem cpuStep_i12 (s : CPU) :
    cpuStep s i12 = { s with pc := s.pc + (-28#21 : BitVec 21).signExtend 64 } := rfl
private theorem cpuStep_i13 (s : CPU) :
    cpuStep s i13 = { cpuAdvance s 2 with mem := store64Mem s.mem (s.reg 12#5) (s.reg 13#5) } := rfl
private theorem cpuStep_i14 (s : CPU) :
    cpuStep s i14 = writeRegCpu (cpuAdvance s 2) 10#5 0#64 := rfl
private theorem cpuStep_i15 (s : CPU) :
    cpuStep s i15 = { s with pc := s.reg 1#5 } := rfl

private theorem writeRegCpu_pc (s : CPU) (r : Reg) (v : Addr) : (writeRegCpu s r v).pc = s.pc := by
  by_cases h : r = 0#5 <;> simp [writeRegCpu, h]

private theorem writeRegCpu_mem (s : CPU) (r : Reg) (v : Addr) : (writeRegCpu s r v).mem = s.mem := by
  by_cases h : r = 0#5 <;> simp [writeRegCpu, h]

private theorem cpuAdvance_mem (s : CPU) (n : Nat) : (cpuAdvance s n).mem = s.mem := rfl

private theorem cpuStep_i13_reg (s : CPU) (r : Reg) : (cpuStep s i13).reg r = s.reg r := rfl
private theorem cpuStep_i12_pc (s : CPU) :
    (cpuStep s i12).pc = s.pc + (-28#21 : BitVec 21).signExtend 64 := by rw [cpuStep_i12]
private theorem cpuStep_i12_mem (s : CPU) : (cpuStep s i12).mem = s.mem := by rw [cpuStep_i12]
private theorem cpuStep_i12_reg (s : CPU) (r : Reg) : (cpuStep s i12).reg r = s.reg r := by rw [cpuStep_i12]; simp [CPU.reg]

private theorem reg_writeRegCpu_ne {s : CPU} {w r : Reg} {v : Addr} (hne : r ≠ w) :
    (writeRegCpu s w v).reg r = s.reg r := by
  by_cases hw : w = 0#5 <;> simp [writeRegCpu, hw, CPU.reg, hne]

private theorem loaded_of_mem_eq {base : Addr} {s s0 : CPU}
    (hl : Loaded base s0) (hm : s.mem = s0.mem) : Loaded base s :=
  ⟨hl.1, hl.2.1, fun i hi => by rw [hm]; exact hl.2.2 i hi⟩

abbrev SailWalk := GenericSailWalk instRet dataAccessesAt cpuStep

private theorem SailWalk.unique {canRead : Addr → Nat → Bool}
    {m m₁' m₂' : SailMachine} {s s₁' s₂' : CPU} {evs₁ evs₂ : List Event}
    (w₁ : SailWalk canRead m s m₁' s₁' evs₁)
    (w₂ : SailWalk canRead m s m₂' s₂' evs₂) :
    m₁' = m₂' ∧ s₁' = s₂' ∧ evs₁ = evs₂ :=
  GenericSailWalk.unique w₁ w₂

def fixEnv (e : Env) : Prop :=
  e.textBytes = bytes0.size ∧
  e.entryOffset = 0 ∧
  e.view = StateAgrees e.canRead e.sail e.cpu ∧
  e.board = Board e.base e.sail ∧
  e.placed = Loaded e.base e.cpu ∧
  e.imageRead = (∀ p, Within e.base.toNat (bytes0.size + 2) p → e.canRead p 1 = true) ∧
  (∀ a, e.canRead a 1 = true → RAMWindow a 1) ∧
  e.execRun = SailWalk e.canRead

def machine : Lantern.Contract.Machine Args :=
  Lantern.Proofs.RISCV64.Contract.machine spec argsList fixEnv

/-! ## Concrete Decode Lemmas -/

private theorem run_currentlyEnabled_pause (s : SailMachine) :
    (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
  simp [currentlyEnabled, hartSupports]

private theorem run_decode_register (word : BitVec 5) (s : SailMachine) :
    (encdec_reg_backwards word).run s = .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) s := rfl

private theorem decode_zero_reg : zreg = .Regidx 0#5 := rfl
private theorem decode_reg_bne (r q : BitVec 5) : ((.Regidx r : regidx) != .Regidx q) = (r != q) := rfl

private theorem dec0 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x618c#16).run s = .ok i0 s := by
  unfold ext_decode_compressed encdec_compressed_backwards i0
  simp (config := {decide := true}) [run_andM, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare, encdec_creg_backwards]

private theorem dec1 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x4681#16).run s = .ok i1 s := by
  unfold ext_decode_compressed encdec_compressed_backwards i1
  simp (config := {decide := true}) [run_andM, run_decode_register, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec2 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x4701#16).run s = .ok i2 s := by
  unfold ext_decode_compressed encdec_compressed_backwards i2
  simp (config := {decide := true}) [run_andM, run_decode_register, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec3 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode 0x00b77f63#32).run s = .ok i3 s := by
  unfold ext_decode encdec_backwards i3
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure,
    run_currentlyEnabled_pause, run_zicfilp_off s b.bare,
    run_decode_register, Sail.BitVec.extractLsb, BitVec.extractLsb,
    ite_false, ite_true]
  congr

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec4 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode 0x00375793#32).run s = .ok i4 s := by
  unfold ext_decode encdec_backwards i4
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure,
    run_currentlyEnabled_pause, run_zicfilp_off s b.bare,
    run_decode_register, Sail.BitVec.extractLsb, BitVec.extractLsb,
    ite_false, ite_true]
  congr

private theorem dec5 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x97aa#16).run s = .ok i5 s := by
  unfold ext_decode_compressed encdec_compressed_backwards i5
  simp (config := {decide := true}) [run_andM, run_decode_register, decode_zero_reg,
    decode_reg_bne, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb,
    run_zca_ok s b.bare]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec6 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode 0x0007c783#32).run s = .ok i6 s := by
  unfold ext_decode encdec_backwards i6
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure,
    run_currentlyEnabled_pause, run_zicfilp_off s b.bare,
    run_decode_register, Sail.BitVec.extractLsb, BitVec.extractLsb,
    ite_false, ite_true]
  congr

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec7 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode 0x00777813#32).run s = .ok i7 s := by
  unfold ext_decode encdec_backwards i7
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure,
    run_currentlyEnabled_pause, run_zicfilp_off s b.bare,
    run_decode_register, Sail.BitVec.extractLsb, BitVec.extractLsb,
    ite_false, ite_true]
  congr

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec8 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode 0x0107d7b3#32).run s = .ok i8 s := by
  unfold ext_decode encdec_backwards i8
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure,
    run_currentlyEnabled_pause, run_zicfilp_off s b.bare,
    run_decode_register, Sail.BitVec.extractLsb, BitVec.extractLsb,
    ite_false, ite_true]
  congr

private theorem dec9 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x8b85#16).run s = .ok i9 s := by
  unfold ext_decode_compressed encdec_compressed_backwards i9
  simp (config := {decide := true}) [run_andM, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare, encdec_creg_backwards]

private theorem dec10 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x96be#16).run s = .ok i10 s := by
  unfold ext_decode_compressed encdec_compressed_backwards i10
  simp (config := {decide := true}) [run_andM, run_decode_register, decode_zero_reg,
    decode_reg_bne, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb,
    run_zca_ok s b.bare]

private theorem dec11 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x0705#16).run s = .ok i11 s := by
  unfold ext_decode_compressed encdec_compressed_backwards i11
  simp (config := {decide := true}) [run_andM, run_decode_register, decode_zero_reg,
    decode_reg_bne, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb,
    run_zca_ok s b.bare]

private theorem dec12 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0xb7d5#16).run s = .ok i12 s := by
  unfold ext_decode_compressed encdec_compressed_backwards i12
  simp (config := {decide := true}) [run_andM, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec13 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0xe214#16).run s = .ok i13 s := by
  unfold ext_decode_compressed encdec_compressed_backwards i13
  simp (config := {decide := true}) [run_andM, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare, encdec_creg_backwards]

private theorem dec14 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x4501#16).run s = .ok i14 s := by
  unfold ext_decode_compressed encdec_compressed_backwards i14
  simp (config := {decide := true}) [run_andM, run_decode_register, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec15 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x8082#16).run s = .ok i15 s := by
  unfold ext_decode_compressed encdec_compressed_backwards i15
  simp (config := {decide := true}) [run_andM, run_decode_register, decode_zero_reg,
    decode_reg_bne, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb,
    run_zca_ok s b.bare]

/-! ## Code & Memory Helpers -/

private theorem canReadSpan_of {canRead : Addr → Nat → Bool} {a : Addr} {k : Nat}
    (h : ∀ j < k, canRead (a + BitVec.ofNat 64 j) 1 = true) :
    canReadSpan canRead a k = true := by
  induction k generalizing a with
  | zero => rfl
  | succ k' ih =>
    simp only [canReadSpan, Bool.and_eq_true]
    refine ⟨?_, ih ?_⟩
    · simpa using h 0 (Nat.zero_lt_succ k')
    · intro j hj
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 1 + j = j + 1 by omega]
      exact h (j + 1) (Nat.succ_lt_succ hj)

private theorem ramWindow_of_canRead8 (canRead : Addr → Nat → Bool)
    (hCR : ∀ a, canRead a 1 = true → RAMWindow a 1)
    {base : Nat} (hfit : Fits base 8)
    (hperm : ∀ j < 8, canRead (addr base + BitVec.ofNat 64 j) 1 = true) :
    RAMWindow (addr base) 8 := by
  have h0 := hCR _ (hperm 0 (by omega))
  have h7 := hCR _ (hperm 7 (by omega))
  simp only [BitVec.add_zero] at h0
  have hb8 : base + 8 ≤ 2 ^ 64 := hfit
  have h7nat : (addr base + BitVec.ofNat 64 7).toNat = base + 7 := by
    simp only [addr, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : base < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 7 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base + 7 < 2 ^ 64)]
  have hbnat : (addr base).toNat = base := by
    rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : base < 2 ^ 64)]
  unfold RAMWindow at h0 h7 ⊢
  rw [h7nat] at h7
  exact ⟨h0.1, by rw [hbnat]; omega⟩

private theorem ramWindow_sub {base : Addr} {len off k : Nat}
    (hwin : RAMWindow base len) (hoff : off + k ≤ len) :
    RAMWindow (base + BitVec.ofNat 64 off) k := by
  unfold RAMWindow at hwin ⊢
  have hbase : base.toNat + off < 2 ^ 64 := by omega
  have heq : (base + BitVec.ofNat 64 off).toNat = base.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
      Nat.mod_eq_of_lt hbase]
  rw [heq]; omega

private theorem within_code_sub {base : Addr} {off k : Nat} (hwin : RAMWindow base 44)
    (hoff : off + k ≤ 44) (himg : ∀ p, Within base.toNat 44 p → canRead p 1 = true) :
    canReadSpan canRead (base + BitVec.ofNat 64 off) k = true := by
  apply canReadSpan_of
  intro j hj
  apply himg
  unfold RAMWindow at hwin
  have hsum : base.toNat + off + j < 2 ^ 64 := by omega
  have heq : ((base + BitVec.ofNat 64 off) + BitVec.ofNat 64 j).toNat = base.toNat + off + j := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off + j < 2 ^ 64), ← Nat.add_assoc, Nat.mod_eq_of_lt hsum]
  unfold Within
  rw [heq]; omega

private theorem pc_mod2_at (base : Addr) (off : Nat) (hwin : RAMWindow base 44)
    (h4 : base.toNat % 4 = 0) (hoff : off ≤ 44) (heven : off % 2 = 0) :
    (base + BitVec.ofNat 64 off).toNat % 2 = 0 := by
  unfold RAMWindow at hwin
  have hsum : base.toNat + off < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
    Nat.mod_eq_of_lt hsum]
  omega

/-! ## Opaque Per-Instruction Step Lemmas -/

private theorem step_0 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hload : Loaded base s)
    (himg : ∀ p, Within base.toNat 44 p → canRead p 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 0)
    (hwinD : RAMWindow (s.reg 11#5) 8) (halD : (s.reg 11#5).toNat % 8 = 0)
    (hcrD : canReadSpan canRead (s.reg 11#5) 8 = true) :
    ∃ m', stepScalar.run m = .ok (some i0) m' ∧
      StateAgrees canRead m' (cpuStep s i0) ∧ ScalarBoard m' := by
  have hw := readValue_code_2 s base bytes0.size linkedByte 0 (by rw [bytes0_size]; decide) hload.2.2
  have hval : ((linkedByte 1).append (linkedByte 0)) = 0x618c#16 := by
    rw [linkedByte_val_0, linkedByte_val_1]; decide
  have hwinP : RAMWindow base 44 := by simpa [bytes0_size] using hload.1
  have hexpand : ∀ ms, (executeSupported i0).run ms =
      .ok (.ExecuteAs (.Make_instruction_L (.LOAD (0#12, .Regidx 11#5, .Regidx 11#5, false, 8)))) ms := by
    intro ms; dsimp only [executeSupported, executeScalar]
    simp [creg2reg_idx, zero_extend]
    decide
  let fall := (cpuAdvance s 2).pc
  have hag_next := hagree.regs.next fall
  have hboard_next := hboard.of_system (SystemRegistersAgree.setNextPC m fall)
  have hexec := execute_LOAD8_RAM (setNextPC m fall) s 11#5 11#5 0#12 hboard_next hag_next
    (hagree.ram.of_mem_eq rfl)
  rw [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero] at hexec
  obtain ⟨m', hret, hbd', hag'⟩ := retire_gpr_expanded m s hagree hboard 2 i0
    (.Make_instruction_L (.LOAD (0#12, .Regidx 11#5, .Regidx 11#5, false, 8)))
    11#5 (read64Mem s.mem (s.reg 11#5)) (hexpand _) (hexec hwinD halD hcrD)
  have hstep := stepScalar_rvc m m' s hagree hboard
    (hpc ▸ pc_mod2_at base 0 hwinP hload.2.1 (by decide) (by decide))
    (hpc ▸ ramWindow_sub hwinP (by decide))
    (fun _ => hpc ▸ ramWindow_sub hwinP (by decide))
    (fun _ => hpc ▸ within_code_sub hwinP (by decide) himg)
    (fun _ => hpc ▸ within_code_sub hwinP (by decide) himg)
    0x618c#16 (hpc ▸ hw.trans hval) (by decide) i0 (dec0 m hboard) hret
  exact ⟨m', hstep, by simpa [cpuStep_i0] using hag', hbd'⟩

private theorem step_1 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hload : Loaded base s)
    (himg : ∀ p, Within base.toNat 44 p → canRead p 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 2) :
    ∃ m', stepScalar.run m = .ok (some i1) m' ∧
      StateAgrees canRead m' (cpuStep s i1) ∧ ScalarBoard m' := by
  have hw := readValue_code_2 s base bytes0.size linkedByte 2 (by rw [bytes0_size]; decide) hload.2.2
  have hval : ((linkedByte 3).append (linkedByte 2)) = 0x4681#16 := by
    rw [linkedByte_val_2, linkedByte_val_3]; decide
  have hwinP : RAMWindow base 44 := by simpa [bytes0_size] using hload.1
  have hexpand : ∀ ms, (executeSupported i1).run ms =
      .ok (.ExecuteAs (.Make_instruction_I (.ITYPE (0#12, .Regidx 0#5, .Regidx 13#5, .ADDI)))) ms := by
    intro ms; dsimp only [executeSupported, executeScalar]
    simp [sign_extend, zreg]
    decide
  let fall := (cpuAdvance s 2).pc
  have hexec := exec_ITYPE (setNextPC m fall) s (hagree.regs.next fall) 0#12 0#5 13#5 .ADDI
  have h0_eq : s.reg 0#5 + BitVec.signExtend 64 0#12 = 0#64 := by simp [CPU.reg]
  dsimp only at hexec; rw [h0_eq] at hexec
  obtain ⟨m', hret, hbd', hag'⟩ := retire_gpr_expanded m s hagree hboard 2 i1
    (.Make_instruction_I (.ITYPE (0#12, .Regidx 0#5, .Regidx 13#5, .ADDI)))
    13#5 0#64 (hexpand _) hexec
  have hstep := stepScalar_rvc m m' s hagree hboard
    (hpc ▸ pc_mod2_at base 2 hwinP hload.2.1 (by decide) (by decide))
    (hpc ▸ ramWindow_sub hwinP (by decide))
    (fun _ => hpc ▸ ramWindow_sub hwinP (by decide))
    (fun _ => hpc ▸ within_code_sub hwinP (by decide) himg)
    (fun _ => hpc ▸ within_code_sub hwinP (by decide) himg)
    0x4681#16 (hpc ▸ hw.trans hval) (by decide) i1 (dec1 m hboard) hret
  exact ⟨m', hstep, by simpa [cpuStep_i1] using hag', hbd'⟩

private theorem step_2 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hload : Loaded base s)
    (himg : ∀ p, Within base.toNat 44 p → canRead p 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 4) :
    ∃ m', stepScalar.run m = .ok (some i2) m' ∧
      StateAgrees canRead m' (cpuStep s i2) ∧ ScalarBoard m' := by
  have hw := readValue_code_2 s base bytes0.size linkedByte 4 (by rw [bytes0_size]; decide) hload.2.2
  have hval : ((linkedByte 5).append (linkedByte 4)) = 0x4701#16 := by
    rw [linkedByte_val_4, linkedByte_val_5]; decide
  have hwinP : RAMWindow base 44 := by simpa [bytes0_size] using hload.1
  have hexpand : ∀ ms, (executeSupported i2).run ms =
      .ok (.ExecuteAs (.Make_instruction_I (.ITYPE (0#12, .Regidx 0#5, .Regidx 14#5, .ADDI)))) ms := by
    intro ms; dsimp only [executeSupported, executeScalar]
    simp [sign_extend, zreg]
    decide
  let fall := (cpuAdvance s 2).pc
  have hexec := exec_ITYPE (setNextPC m fall) s (hagree.regs.next fall) 0#12 0#5 14#5 .ADDI
  have h0_eq : s.reg 0#5 + BitVec.signExtend 64 0#12 = 0#64 := by simp [CPU.reg]
  dsimp only at hexec; rw [h0_eq] at hexec
  obtain ⟨m', hret, hbd', hag'⟩ := retire_gpr_expanded m s hagree hboard 2 i2
    (.Make_instruction_I (.ITYPE (0#12, .Regidx 0#5, .Regidx 14#5, .ADDI)))
    14#5 0#64 (hexpand _) hexec
  have hstep := stepScalar_rvc m m' s hagree hboard
    (hpc ▸ pc_mod2_at base 4 hwinP hload.2.1 (by decide) (by decide))
    (hpc ▸ ramWindow_sub hwinP (by decide))
    (fun _ => hpc ▸ ramWindow_sub hwinP (by decide))
    (fun _ => hpc ▸ within_code_sub hwinP (by decide) himg)
    (fun _ => hpc ▸ within_code_sub hwinP (by decide) himg)
    0x4701#16 (hpc ▸ hw.trans hval) (by decide) i2 (dec2 m hboard) hret
  exact ⟨m', hstep, by simpa [cpuStep_i2] using hag', hbd'⟩

private theorem step_3 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hload : Loaded base s)
    (himg : ∀ p, Within base.toNat 44 p → canRead p 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 6) :
    ∃ m', stepScalar.run m = .ok (some i3) m' ∧
      StateAgrees canRead m' (cpuStep s i3) ∧ ScalarBoard m' := by
  have hw := readValue_code_4 s base bytes0.size linkedByte 6 (by rw [bytes0_size]; decide) hload.2.2
  have hval : ((((linkedByte 9).append (linkedByte 8)).append (linkedByte 7)).append (linkedByte 6)) =
      0x00b77f63#32 := by
    rw [linkedByte_val_6, linkedByte_val_7, linkedByte_val_8, linkedByte_val_9]; decide
  have hrvc : isRVC (readValue s.mem s.pc 2) = false := by
    have h2 := readValue_code_2 s base bytes0.size linkedByte 6 (by rw [bytes0_size]; decide) hload.2.2
    rw [hpc, h2, linkedByte_val_6, linkedByte_val_7]; decide
  have hwinP : RAMWindow base 44 := by simpa [bytes0_size] using hload.1
  let fall := (cpuAdvance s 4).pc
  have hpc2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_at base 6 hwinP hload.2.1 (by decide) (by decide)
  have hexec := run_BTYPE_BGEU (setNextPC m fall) s (hagree.regs.next fall)
    (hboard.of_system (SystemRegistersAgree.setNextPC m fall)) 14#5 11#5 30#13
    (by decide) hpc2
  have h30 : (30#13 : BitVec 13).signExtend 64 = 30#64 := by decide
  rw [h30] at hexec
  have hcond_rw : (if (s.reg 11#5).toNat ≤ (s.reg 14#5).toNat then setNextPC (setNextPC m fall) (s.pc + 30#64)
      else setNextPC m fall) =
      (if decide ((s.reg 11#5).toNat ≤ (s.reg 14#5).toNat) then setNextPC (setNextPC m fall) (s.pc + 30#64)
      else setNextPC m fall) := by
    by_cases hc : (s.reg 11#5).toNat ≤ (s.reg 14#5).toNat <;> simp [hc]
  rw [hcond_rw] at hexec
  obtain ⟨m', hret, hbd', hag'⟩ := retire_branch m s hagree hboard 4 i3
    (decide ((s.reg 11#5).toNat ≤ (s.reg 14#5).toNat)) (s.pc + 30#64) hexec
  have hstep := stepScalar_base m m' s hagree hboard hpc2
    (hpc ▸ ramWindow_sub hwinP (by decide))
    (fun _ => hpc ▸ within_code_sub hwinP (by decide) himg)
    (fun _ => hpc ▸ within_code_sub hwinP (by decide) himg)
    (fun _ => by
      rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact within_code_sub hwinP (by decide) himg)
    0x00b77f63#32 (hpc ▸ hw.trans hval) hrvc i3 (dec3 m hboard) hret
  have hcpu_eq : cpuStep s i3 =
      { s with pc := if decide ((s.reg 11#5).toNat ≤ (s.reg 14#5).toNat) then s.pc + 30#64 else fall } := by
    rw [cpuStep_i3]
    by_cases hc : (s.reg 11#5).toNat ≤ (s.reg 14#5).toNat <;> simp [hc, fall]
  exact ⟨m', hstep, hcpu_eq ▸ hag', hbd'⟩

private theorem step_4 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hload : Loaded base s)
    (himg : ∀ p, Within base.toNat 44 p → canRead p 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 10) :
    ∃ m', stepScalar.run m = .ok (some i4) m' ∧
      StateAgrees canRead m' (cpuStep s i4) ∧ ScalarBoard m' := by
  have hw := readValue_code_4 s base bytes0.size linkedByte 10 (by rw [bytes0_size]; decide) hload.2.2
  have hval : ((((linkedByte 13).append (linkedByte 12)).append (linkedByte 11)).append (linkedByte 10)) =
      0x00375793#32 := by
    rw [linkedByte_val_10, linkedByte_val_11, linkedByte_val_12, linkedByte_val_13]; decide
  have hrvc : isRVC (readValue s.mem s.pc 2) = false := by
    have h2 := readValue_code_2 s base bytes0.size linkedByte 10 (by rw [bytes0_size]; decide) hload.2.2
    rw [hpc, h2, linkedByte_val_10, linkedByte_val_11]; decide
  have hwinP : RAMWindow base 44 := by simpa [bytes0_size] using hload.1
  let fall := (cpuAdvance s 4).pc
  have hexec := exec_SHIFTIOP (setNextPC m fall) s (hagree.regs.next fall) 3#6 14#5 15#5 .SRLI
  obtain ⟨m', hret, hbd', hag'⟩ := retire_gpr m s hagree hboard 4 i4 15#5
    (s.reg 14#5 >>> 3) hexec
  have hstep := stepScalar_base m m' s hagree hboard
    (hpc ▸ pc_mod2_at base 10 hwinP hload.2.1 (by decide) (by decide))
    (hpc ▸ ramWindow_sub hwinP (by decide))
    (fun _ => hpc ▸ within_code_sub hwinP (by decide) himg)
    (fun _ => hpc ▸ within_code_sub hwinP (by decide) himg)
    (fun _ => by
      rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact within_code_sub hwinP (by decide) himg)
    0x00375793#32 (hpc ▸ hw.trans hval) hrvc i4 (dec4 m hboard) hret
  exact ⟨m', hstep, by simpa [cpuStep_i4] using hag', hbd'⟩

private theorem step_5 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hload : Loaded base s)
    (himg : ∀ p, Within base.toNat 44 p → canRead p 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 14) :
    ∃ m', stepScalar.run m = .ok (some i5) m' ∧
      StateAgrees canRead m' (cpuStep s i5) ∧ ScalarBoard m' := by
  have hw := readValue_code_2 s base bytes0.size linkedByte 14 (by rw [bytes0_size]; decide) hload.2.2
  have hval : ((linkedByte 15).append (linkedByte 14)) = 0x97aa#16 := by
    rw [linkedByte_val_14, linkedByte_val_15]; decide
  have hwinP : RAMWindow base 44 := by simpa [bytes0_size] using hload.1
  have hexpand : ∀ ms, (executeSupported i5).run ms =
      .ok (.ExecuteAs (.Make_instruction_R (.RTYPE (.Regidx 10#5, .Regidx 15#5, .Regidx 15#5, .ADD)))) ms := by
    intro ms; dsimp only [executeSupported, executeScalar]; rfl
  let fall := (cpuAdvance s 2).pc
  have hexec := exec_RTYPE (setNextPC m fall) s (hagree.regs.next fall) 10#5 15#5 15#5 .ADD
  obtain ⟨m', hret, hbd', hag'⟩ := retire_gpr_expanded m s hagree hboard 2 i5
    (.Make_instruction_R (.RTYPE (.Regidx 10#5, .Regidx 15#5, .Regidx 15#5, .ADD)))
    15#5 (s.reg 15#5 + s.reg 10#5) (hexpand _) hexec
  have hstep := stepScalar_rvc m m' s hagree hboard
    (hpc ▸ pc_mod2_at base 14 hwinP hload.2.1 (by decide) (by decide))
    (hpc ▸ ramWindow_sub hwinP (by decide))
    (fun _ => hpc ▸ ramWindow_sub hwinP (by decide))
    (fun _ => hpc ▸ within_code_sub hwinP (by decide) himg)
    (fun _ => hpc ▸ within_code_sub hwinP (by decide) himg)
    0x97aa#16 (hpc ▸ hw.trans hval) (by decide) i5 (dec5 m hboard) hret
  exact ⟨m', hstep, by simpa [cpuStep_i5] using hag', hbd'⟩

private theorem step_6 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hload : Loaded base s)
    (himg : ∀ p, Within base.toNat 44 p → canRead p 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 16)
    (hwinD : RAMWindow (s.reg 15#5) 1) (hcrD : canReadSpan canRead (s.reg 15#5) 1 = true) :
    ∃ m', stepScalar.run m = .ok (some i6) m' ∧
      StateAgrees canRead m' (cpuStep s i6) ∧ ScalarBoard m' := by
  have hw := readValue_code_4 s base bytes0.size linkedByte 16 (by rw [bytes0_size]; decide) hload.2.2
  have hval : ((((linkedByte 19).append (linkedByte 18)).append (linkedByte 17)).append (linkedByte 16)) =
      0x0007c783#32 := by
    rw [linkedByte_val_16, linkedByte_val_17, linkedByte_val_18, linkedByte_val_19]; decide
  have hrvc : isRVC (readValue s.mem s.pc 2) = false := by
    have h2 := readValue_code_2 s base bytes0.size linkedByte 16 (by rw [bytes0_size]; decide) hload.2.2
    rw [hpc, h2, linkedByte_val_16, linkedByte_val_17]; decide
  have hwinP : RAMWindow base 44 := by simpa [bytes0_size] using hload.1
  let fall := (cpuAdvance s 4).pc
  have hexec := execute_LOAD1_RAM (setNextPC m fall) s 15#5 15#5 0#12 true
    (hboard.of_system (SystemRegistersAgree.setNextPC m fall))
    (hagree.regs.next fall) (hagree.ram.of_mem_eq rfl)
  rw [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero] at hexec
  simp only [↓reduceIte] at hexec
  obtain ⟨m', hret, hbd', hag'⟩ := retire_gpr m s hagree hboard 4 i6 15#5
    ((s.mem (s.reg 15#5)).zeroExtend 64) (hexec hwinD hcrD)
  have hstep := stepScalar_base m m' s hagree hboard
    (hpc ▸ pc_mod2_at base 16 hwinP hload.2.1 (by decide) (by decide))
    (hpc ▸ ramWindow_sub hwinP (by decide))
    (fun _ => hpc ▸ within_code_sub hwinP (by decide) himg)
    (fun _ => hpc ▸ within_code_sub hwinP (by decide) himg)
    (fun _ => by
      rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact within_code_sub hwinP (by decide) himg)
    0x0007c783#32 (hpc ▸ hw.trans hval) hrvc i6 (dec6 m hboard) hret
  exact ⟨m', hstep, by simpa [cpuStep_i6] using hag', hbd'⟩

private theorem step_7 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hload : Loaded base s)
    (himg : ∀ p, Within base.toNat 44 p → canRead p 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 20) :
    ∃ m', stepScalar.run m = .ok (some i7) m' ∧
      StateAgrees canRead m' (cpuStep s i7) ∧ ScalarBoard m' := by
  have hw := readValue_code_4 s base bytes0.size linkedByte 20 (by rw [bytes0_size]; decide) hload.2.2
  have hval : ((((linkedByte 23).append (linkedByte 22)).append (linkedByte 21)).append (linkedByte 20)) =
      0x00777813#32 := by
    rw [linkedByte_val_20, linkedByte_val_21, linkedByte_val_22, linkedByte_val_23]; decide
  have hrvc : isRVC (readValue s.mem s.pc 2) = false := by
    have h2 := readValue_code_2 s base bytes0.size linkedByte 20 (by rw [bytes0_size]; decide) hload.2.2
    rw [hpc, h2, linkedByte_val_20, linkedByte_val_21]; decide
  have hwinP : RAMWindow base 44 := by simpa [bytes0_size] using hload.1
  let fall := (cpuAdvance s 4).pc
  have hexec := exec_ITYPE (setNextPC m fall) s (hagree.regs.next fall) 7#12 14#5 16#5 .ANDI
  rw [show (7#12 : BitVec 12).signExtend 64 = 7#64 from by decide] at hexec
  obtain ⟨m', hret, hbd', hag'⟩ := retire_gpr m s hagree hboard 4 i7 16#5
    (s.reg 14#5 &&& 7#64) hexec
  have hstep := stepScalar_base m m' s hagree hboard
    (hpc ▸ pc_mod2_at base 20 hwinP hload.2.1 (by decide) (by decide))
    (hpc ▸ ramWindow_sub hwinP (by decide))
    (fun _ => hpc ▸ within_code_sub hwinP (by decide) himg)
    (fun _ => hpc ▸ within_code_sub hwinP (by decide) himg)
    (fun _ => by
      rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact within_code_sub hwinP (by decide) himg)
    0x00777813#32 (hpc ▸ hw.trans hval) hrvc i7 (dec7 m hboard) hret
  exact ⟨m', hstep, by simpa [cpuStep_i7] using hag', hbd'⟩

private theorem step_8 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hload : Loaded base s)
    (himg : ∀ p, Within base.toNat 44 p → canRead p 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 24) :
    ∃ m', stepScalar.run m = .ok (some i8) m' ∧
      StateAgrees canRead m' (cpuStep s i8) ∧ ScalarBoard m' := by
  have hw := readValue_code_4 s base bytes0.size linkedByte 24 (by rw [bytes0_size]; decide) hload.2.2
  have hval : ((((linkedByte 27).append (linkedByte 26)).append (linkedByte 25)).append (linkedByte 24)) =
      0x0107d7b3#32 := by
    rw [linkedByte_val_24, linkedByte_val_25, linkedByte_val_26, linkedByte_val_27]; decide
  have hrvc : isRVC (readValue s.mem s.pc 2) = false := by
    have h2 := readValue_code_2 s base bytes0.size linkedByte 24 (by rw [bytes0_size]; decide) hload.2.2
    rw [hpc, h2, linkedByte_val_24, linkedByte_val_25]; decide
  have hwinP : RAMWindow base 44 := by simpa [bytes0_size] using hload.1
  let fall := (cpuAdvance s 4).pc
  have hexec := exec_RTYPE (setNextPC m fall) s (hagree.regs.next fall) 16#5 15#5 15#5 .SRL
  obtain ⟨m', hret, hbd', hag'⟩ := retire_gpr m s hagree hboard 4 i8 15#5
    (s.reg 15#5 >>> ((s.reg 16#5).setWidth 6).toNat) hexec
  have hstep := stepScalar_base m m' s hagree hboard
    (hpc ▸ pc_mod2_at base 24 hwinP hload.2.1 (by decide) (by decide))
    (hpc ▸ ramWindow_sub hwinP (by decide))
    (fun _ => hpc ▸ within_code_sub hwinP (by decide) himg)
    (fun _ => hpc ▸ within_code_sub hwinP (by decide) himg)
    (fun _ => by
      rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact within_code_sub hwinP (by decide) himg)
    0x0107d7b3#32 (hpc ▸ hw.trans hval) hrvc i8 (dec8 m hboard) hret
  exact ⟨m', hstep, by simpa [cpuStep_i8] using hag', hbd'⟩

private theorem step_9 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hload : Loaded base s)
    (himg : ∀ p, Within base.toNat 44 p → canRead p 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 28) :
    ∃ m', stepScalar.run m = .ok (some i9) m' ∧
      StateAgrees canRead m' (cpuStep s i9) ∧ ScalarBoard m' := by
  have hw := readValue_code_2 s base bytes0.size linkedByte 28 (by rw [bytes0_size]; decide) hload.2.2
  have hval : ((linkedByte 29).append (linkedByte 28)) = 0x8b85#16 := by
    rw [linkedByte_val_28, linkedByte_val_29]; decide
  have hwinP : RAMWindow base 44 := by simpa [bytes0_size] using hload.1
  have hexpand : ∀ ms, (executeSupported i9).run ms =
      .ok (.ExecuteAs (.Make_instruction_I (.ITYPE (1#12, .Regidx 15#5, .Regidx 15#5, .ANDI)))) ms := by
    intro ms; dsimp only [executeSupported, executeScalar]
    simp [creg2reg_idx, sign_extend, zero_extend]
    decide
  let fall := (cpuAdvance s 2).pc
  have hexec := exec_ITYPE (setNextPC m fall) s (hagree.regs.next fall) 1#12 15#5 15#5 .ANDI
  rw [show (1#12 : BitVec 12).signExtend 64 = 1#64 from by decide] at hexec
  obtain ⟨m', hret, hbd', hag'⟩ := retire_gpr_expanded m s hagree hboard 2 i9
    (.Make_instruction_I (.ITYPE (1#12, .Regidx 15#5, .Regidx 15#5, .ANDI)))
    15#5 (s.reg 15#5 &&& 1#64) (hexpand _) hexec
  have hstep := stepScalar_rvc m m' s hagree hboard
    (hpc ▸ pc_mod2_at base 28 hwinP hload.2.1 (by decide) (by decide))
    (hpc ▸ ramWindow_sub hwinP (by decide))
    (fun _ => hpc ▸ ramWindow_sub hwinP (by decide))
    (fun _ => hpc ▸ within_code_sub hwinP (by decide) himg)
    (fun _ => hpc ▸ within_code_sub hwinP (by decide) himg)
    0x8b85#16 (hpc ▸ hw.trans hval) (by decide) i9 (dec9 m hboard) hret
  exact ⟨m', hstep, by simpa [cpuStep_i9] using hag', hbd'⟩

private theorem step_10 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hload : Loaded base s)
    (himg : ∀ p, Within base.toNat 44 p → canRead p 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 30) :
    ∃ m', stepScalar.run m = .ok (some i10) m' ∧
      StateAgrees canRead m' (cpuStep s i10) ∧ ScalarBoard m' := by
  have hw := readValue_code_2 s base bytes0.size linkedByte 30 (by rw [bytes0_size]; decide) hload.2.2
  have hval : ((linkedByte 31).append (linkedByte 30)) = 0x96be#16 := by
    rw [linkedByte_val_30, linkedByte_val_31]; decide
  have hwinP : RAMWindow base 44 := by simpa [bytes0_size] using hload.1
  have hexpand : ∀ ms, (executeSupported i10).run ms =
      .ok (.ExecuteAs (.Make_instruction_R (.RTYPE (.Regidx 15#5, .Regidx 13#5, .Regidx 13#5, .ADD)))) ms := by
    intro ms; dsimp only [executeSupported, executeScalar]; rfl
  let fall := (cpuAdvance s 2).pc
  have hexec := exec_RTYPE (setNextPC m fall) s (hagree.regs.next fall) 15#5 13#5 13#5 .ADD
  obtain ⟨m', hret, hbd', hag'⟩ := retire_gpr_expanded m s hagree hboard 2 i10
    (.Make_instruction_R (.RTYPE (.Regidx 15#5, .Regidx 13#5, .Regidx 13#5, .ADD)))
    13#5 (s.reg 13#5 + s.reg 15#5) (hexpand _) hexec
  have hstep := stepScalar_rvc m m' s hagree hboard
    (hpc ▸ pc_mod2_at base 30 hwinP hload.2.1 (by decide) (by decide))
    (hpc ▸ ramWindow_sub hwinP (by decide))
    (fun _ => hpc ▸ ramWindow_sub hwinP (by decide))
    (fun _ => hpc ▸ within_code_sub hwinP (by decide) himg)
    (fun _ => hpc ▸ within_code_sub hwinP (by decide) himg)
    0x96be#16 (hpc ▸ hw.trans hval) (by decide) i10 (dec10 m hboard) hret
  exact ⟨m', hstep, by simpa [cpuStep_i10] using hag', hbd'⟩

private theorem step_11 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hload : Loaded base s)
    (himg : ∀ p, Within base.toNat 44 p → canRead p 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 32) :
    ∃ m', stepScalar.run m = .ok (some i11) m' ∧
      StateAgrees canRead m' (cpuStep s i11) ∧ ScalarBoard m' := by
  have hw := readValue_code_2 s base bytes0.size linkedByte 32 (by rw [bytes0_size]; decide) hload.2.2
  have hval : ((linkedByte 33).append (linkedByte 32)) = 0x0705#16 := by
    rw [linkedByte_val_32, linkedByte_val_33]; decide
  have hwinP : RAMWindow base 44 := by simpa [bytes0_size] using hload.1
  have hexpand : ∀ ms, (executeSupported i11).run ms =
      .ok (.ExecuteAs (.Make_instruction_I (.ITYPE (1#12, .Regidx 14#5, .Regidx 14#5, .ADDI)))) ms := by
    intro ms; dsimp only [executeSupported, executeScalar]
    simp [sign_extend, Sail.BitVec.signExtend]
  let fall := (cpuAdvance s 2).pc
  have hexec := exec_ITYPE (setNextPC m fall) s (hagree.regs.next fall) 1#12 14#5 14#5 .ADDI
  rw [show (1#12 : BitVec 12).signExtend 64 = 1#64 from by decide] at hexec
  obtain ⟨m', hret, hbd', hag'⟩ := retire_gpr_expanded m s hagree hboard 2 i11
    (.Make_instruction_I (.ITYPE (1#12, .Regidx 14#5, .Regidx 14#5, .ADDI)))
    14#5 (s.reg 14#5 + 1#64) (hexpand _) hexec
  have hstep := stepScalar_rvc m m' s hagree hboard
    (hpc ▸ pc_mod2_at base 32 hwinP hload.2.1 (by decide) (by decide))
    (hpc ▸ ramWindow_sub hwinP (by decide))
    (fun _ => hpc ▸ ramWindow_sub hwinP (by decide))
    (fun _ => hpc ▸ within_code_sub hwinP (by decide) himg)
    (fun _ => hpc ▸ within_code_sub hwinP (by decide) himg)
    0x0705#16 (hpc ▸ hw.trans hval) (by decide) i11 (dec11 m hboard) hret
  exact ⟨m', hstep, by simpa [cpuStep_i11] using hag', hbd'⟩

private theorem step_12 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hload : Loaded base s)
    (himg : ∀ p, Within base.toNat 44 p → canRead p 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 34) :
    ∃ m', stepScalar.run m = .ok (some i12) m' ∧
      StateAgrees canRead m' (cpuStep s i12) ∧ ScalarBoard m' := by
  have hw := readValue_code_2 s base bytes0.size linkedByte 34 (by rw [bytes0_size]; decide) hload.2.2
  have hval : ((linkedByte 35).append (linkedByte 34)) = 0xb7d5#16 := by
    rw [linkedByte_val_34, linkedByte_val_35]; decide
  have hwinP : RAMWindow base 44 := by simpa [bytes0_size] using hload.1
  have hexpand : ∀ ms, (executeSupported i12).run ms =
      .ok (.ExecuteAs (.Make_instruction_J (.JAL (-28#21, .Regidx 0#5)))) ms := by
    intro ms; dsimp only [executeSupported, executeScalar]; simp [zreg]; decide
  let fall := (cpuAdvance s 2).pc
  have hpc2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_at base 34 hwinP hload.2.1 (by decide) (by decide)
  have hexec := run_JAL (setNextPC m fall) s (hagree.regs.next fall)
    (hboard.of_system (SystemRegistersAgree.setNextPC m fall)) 0#5 (-28#21) fall
    (lookup_setNextPC m fall) (by decide) hpc2
  obtain ⟨m', hret, hbd', hag'⟩ := retire_jump_expanded m s hagree hboard 2 i12
    (.Make_instruction_J (.JAL (-28#21, .Regidx 0#5))) (s.pc + (-28#21 : BitVec 21).signExtend 64)
    (hexpand _) hexec
  have hstep := stepScalar_rvc m m' s hagree hboard hpc2
    (hpc ▸ ramWindow_sub hwinP (by decide))
    (fun _ => hpc ▸ ramWindow_sub hwinP (by decide))
    (fun _ => hpc ▸ within_code_sub hwinP (by decide) himg)
    (fun _ => hpc ▸ within_code_sub hwinP (by decide) himg)
    0xb7d5#16 (hpc ▸ hw.trans hval) (by decide) i12 (dec12 m hboard) hret
  exact ⟨m', hstep, by simpa [cpuStep_i12] using hag', hbd'⟩

private theorem step_13 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hload : Loaded base s)
    (himg : ∀ p, Within base.toNat 44 p → canRead p 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 36)
    (hwinD : RAMWindow (s.reg 12#5) 8) (halD : (s.reg 12#5).toNat % 8 = 0) :
    ∃ m', stepScalar.run m = .ok (some i13) m' ∧
      StateAgrees canRead m' (cpuStep s i13) ∧ ScalarBoard m' := by
  have hw := readValue_code_2 s base bytes0.size linkedByte 36 (by rw [bytes0_size]; decide) hload.2.2
  have hval : ((linkedByte 37).append (linkedByte 36)) = 0xe214#16 := by
    rw [linkedByte_val_36, linkedByte_val_37]; decide
  have hwinP : RAMWindow base 44 := by simpa [bytes0_size] using hload.1
  have hexpand : ∀ ms, (executeSupported i13).run ms =
      .ok (.ExecuteAs (.Make_instruction_S (.STORE (0#12, .Regidx 13#5, .Regidx 12#5, 8)))) ms := by
    intro ms; dsimp only [executeSupported, executeScalar]
    simp [creg2reg_idx, zero_extend]
    decide
  let fall := (cpuAdvance s 2).pc
  have hboard_next := hboard.of_system (SystemRegistersAgree.setNextPC m fall)
  have hag_next : RegistersAgree (setNextPC m fall) s := hagree.regs.next fall
  have hram_next : RAMAgrees canRead s.mem (setNextPC m fall) := hagree.ram.of_mem_eq rfl
  have h0_12 : (0#12 : BitVec 12).signExtend 64 = 0#64 := rfl
  obtain ⟨m_s, hexec, hms_regs, hms_ram⟩ := execute_STORE8_RAM (setNextPC m fall) s 13#5 12#5 0#12
    hboard_next hag_next hram_next (by simpa [h0_12] using hwinD) (by simpa [h0_12] using halD)
  rw [h0_12, BitVec.add_zero] at hms_ram
  have hboard_s : ScalarBoard m_s := hboard_next.of_regs_eq hms_regs
  have hregs_s : RegistersAgree m_s s := SailData.RegistersAgree.of_regs_eq hag_next hms_regs
  have hs_next : RegistersAgree (setPC m_s fall) { s with pc := fall } := hregs_s.setPC fall
  have hret : (retireScalar 2 i13).run m = .ok true (setPC m_s fall) := by
    dsimp only [fall] at hexec
    simp only [retireScalar, run_bind, run_get_arch_pc m s hagree.regs, run_set_next_pc, ← cpuAdvance_pc]
    simp only [hexpand, hexec, run_bind, run_pure]
    dsimp only [fall]
    rw [run_tick_pc _ (cpuAdvance s 2).pc (by rw [hms_regs]; exact lookup_setNextPC m _)]
  have hstep := stepScalar_rvc m (setPC m_s fall) s hagree hboard
    (hpc ▸ pc_mod2_at base 36 hwinP hload.2.1 (by decide) (by decide))
    (hpc ▸ ramWindow_sub hwinP (by decide))
    (fun _ => hpc ▸ ramWindow_sub hwinP (by decide))
    (fun _ => hpc ▸ within_code_sub hwinP (by decide) himg)
    (fun _ => hpc ▸ within_code_sub hwinP (by decide) himg)
    0xe214#16 (hpc ▸ hw.trans hval) (by decide) i13 (dec13 m hboard) hret
  have hcpu_eq : cpuStep s i13 = { s with pc := fall, mem := store64Mem s.mem (s.reg 12#5) (s.reg 13#5) } := rfl
  refine ⟨setPC m_s fall, hstep, ?_, hboard_s.of_system (SystemRegistersAgree.setPC m_s fall)⟩
  rw [hcpu_eq]
  refine ⟨⟨hs_next.pc, hs_next.gprs⟩, ?_⟩
  have hram_eq : store64Mem s.mem (s.reg 12#5) (s.reg 13#5) =
      (fun p =>
        if p = s.reg 12#5 + 7#64 then (s.reg 13#5).extractLsb' 56 8
        else if p = s.reg 12#5 + 6#64 then (s.reg 13#5).extractLsb' 48 8
        else if p = s.reg 12#5 + 5#64 then (s.reg 13#5).extractLsb' 40 8
        else if p = s.reg 12#5 + 4#64 then (s.reg 13#5).extractLsb' 32 8
        else if p = s.reg 12#5 + 3#64 then (s.reg 13#5).extractLsb' 24 8
        else if p = s.reg 12#5 + 2#64 then (s.reg 13#5).extractLsb' 16 8
        else if p = s.reg 12#5 + 1#64 then (s.reg 13#5).extractLsb' 8 8
        else if p = s.reg 12#5 then (s.reg 13#5).extractLsb' 0 8
        else s.mem p) := rfl
  rw [hram_eq]
  exact hms_ram.of_mem_eq rfl

private theorem step_14 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hload : Loaded base s)
    (himg : ∀ p, Within base.toNat 44 p → canRead p 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 38) :
    ∃ m', stepScalar.run m = .ok (some i14) m' ∧
      StateAgrees canRead m' (cpuStep s i14) ∧ ScalarBoard m' := by
  have hw := readValue_code_2 s base bytes0.size linkedByte 38 (by rw [bytes0_size]; decide) hload.2.2
  have hval : ((linkedByte 39).append (linkedByte 38)) = 0x4501#16 := by
    rw [linkedByte_val_38, linkedByte_val_39]; decide
  have hwinP : RAMWindow base 44 := by simpa [bytes0_size] using hload.1
  have hexpand : ∀ ms, (executeSupported i14).run ms =
      .ok (.ExecuteAs (.Make_instruction_I (.ITYPE (0#12, .Regidx 0#5, .Regidx 10#5, .ADDI)))) ms := by
    intro ms; dsimp only [executeSupported, executeScalar]
    simp [sign_extend, zreg]
    decide
  let fall := (cpuAdvance s 2).pc
  have hexec := exec_ITYPE (setNextPC m fall) s (hagree.regs.next fall) 0#12 0#5 10#5 .ADDI
  have h0_eq : s.reg 0#5 + BitVec.signExtend 64 0#12 = 0#64 := by simp [CPU.reg]
  dsimp only at hexec; rw [h0_eq] at hexec
  obtain ⟨m', hret, hbd', hag'⟩ := retire_gpr_expanded m s hagree hboard 2 i14
    (.Make_instruction_I (.ITYPE (0#12, .Regidx 0#5, .Regidx 10#5, .ADDI)))
    10#5 0#64 (hexpand _) hexec
  have hstep := stepScalar_rvc m m' s hagree hboard
    (hpc ▸ pc_mod2_at base 38 hwinP hload.2.1 (by decide) (by decide))
    (hpc ▸ ramWindow_sub hwinP (by decide))
    (fun _ => hpc ▸ ramWindow_sub hwinP (by decide))
    (fun _ => hpc ▸ within_code_sub hwinP (by decide) himg)
    (fun _ => hpc ▸ within_code_sub hwinP (by decide) himg)
    0x4501#16 (hpc ▸ hw.trans hval) (by decide) i14 (dec14 m hboard) hret
  exact ⟨m', hstep, by simpa [cpuStep_i14] using hag', hbd'⟩

private theorem step_15 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hload : Loaded base s)
    (himg : ∀ p, Within base.toNat 44 p → canRead p 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 40)
    (hra : (s.reg 1#5).toNat % 2 = 0) :
    ∃ m', stepScalar.run m = .ok (some i15) m' ∧
      StateAgrees canRead m' (cpuStep s i15) ∧ ScalarBoard m' := by
  have hw := readValue_code_2 s base bytes0.size linkedByte 40 (by rw [bytes0_size]; decide) hload.2.2
  have hval : ((linkedByte 41).append (linkedByte 40)) = 0x8082#16 := by
    rw [linkedByte_val_40, linkedByte_val_41]; decide
  have hwinP : RAMWindow base 44 := by simpa [bytes0_size] using hload.1
  have hexpand : ∀ ms, (executeSupported i15).run ms =
      .ok (.ExecuteAs (.Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5)))) ms := by
    intro ms; dsimp only [executeSupported, executeScalar]; rfl
  let fall := (cpuAdvance s 2).pc
  have hexec := run_JALR_zero (setNextPC m fall) s (hagree.regs.next fall)
    (hboard.of_system (SystemRegistersAgree.setNextPC m fall)) 1#5 0#5 fall
    (lookup_setNextPC m fall) hra
  obtain ⟨m', hret, hbd', hag'⟩ := retire_jump_expanded m s hagree hboard 2 i15
    (.Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5))) (s.reg 1#5) (hexpand _) hexec
  have hstep := stepScalar_rvc m m' s hagree hboard
    (hpc ▸ pc_mod2_at base 40 hwinP hload.2.1 (by decide) (by decide))
    (hpc ▸ ramWindow_sub hwinP (by decide))
    (fun _ => hpc ▸ ramWindow_sub hwinP (by decide))
    (fun _ => hpc ▸ within_code_sub hwinP (by decide) himg)
    (fun _ => hpc ▸ within_code_sub hwinP (by decide) himg)
    0x8082#16 (hpc ▸ hw.trans hval) (by decide) i15 (dec15 m hboard) hret
  exact ⟨m', hstep, by simpa [cpuStep_i15] using hag', hbd'⟩

/-! ## Value & Bitvector Helpers -/

private theorem addr_add_nat_eq {a k : Nat} (hk : a + k < 2 ^ 64) :
    addr a + BitVec.ofNat 64 k = addr (a + k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [addr, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : a < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
    Nat.mod_eq_of_lt hk]

private theorem ushiftRight3_ofNat {k : Nat} (hk : k < 2 ^ 64) :
    (BitVec.ofNat 64 k) >>> 3 = BitVec.ofNat 64 (k / 8) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk,
    Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega : k / 8 < 2 ^ 64)]

private theorem and7_ofNat {k : Nat} (hk : k < 2 ^ 64) :
    BitVec.ofNat 64 k &&& 7#64 = BitVec.ofNat 64 (k % 8) := by
  have hmod8 : k % 8 < 8 := Nat.mod_lt k (by decide)
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk,
    show (7#64 : Addr).toNat = 7 from rfl,
    show k &&& 7 = k % 8 by rw [show (7 : Nat) = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod],
    Nat.mod_eq_of_lt (by omega : k % 8 < 2 ^ 64)]

private theorem bit_val_eq (b : BitVec 8) (j : Nat) (hj : j < 8) :
    (((b.zeroExtend 64 >>> ((BitVec.ofNat 64 j).setWidth 6).toNat) &&& 1#64)) =
      BitVec.ofNat 64 (b.getLsbD j).toNat := by
  have hb : b.toNat < 256 := b.isLt
  have hsh : ((BitVec.ofNat 64 j).setWidth 6).toNat = j := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : j < 2 ^ 6)]
  rw [hsh]
  have hz : (b.zeroExtend 64).toNat = b.toNat := by
    change (b.setWidth 64).toNat = b.toNat
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, hz,
    show (1#64 : Addr).toNat = 1 from rfl, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by cases b.getLsbD j <;> decide)]
  simp only [Nat.and_one_is_mod, BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow]
  have hm2 : (b.toNat / 2 ^ j) % 2 < 2 := Nat.mod_lt _ (by decide)
  by_cases hodd : (b.toNat / 2 ^ j) % 2 = 1
  · simp [hodd]
  · have hz0 : (b.toNat / 2 ^ j) % 2 = 0 := by omega
    simp [hz0]

private theorem u64At_eq_u64At_of_eq (m₁ m₂ : Lantern.Reference.Memory) (base : Nat)
    (h : ∀ j < 8, m₁ (addr (base + j)) = m₂ (addr (base + j))) :
    u64At m₁ base = u64At m₂ base := by
  unfold u64At
  have hrec : ∀ w off, off + w ≤ 8 → readLE m₁ (base + off) w = readLE m₂ (base + off) w := by
    intro w
    induction w with
    | zero => intro _ _; rfl
    | succ w ih =>
      intro off hoff
      unfold readLE
      have hb : byteAt m₁ (base + off) = byteAt m₂ (base + off) := by
        unfold byteAt; rw [h off (by omega)]
      rw [hb, Nat.add_assoc, ih (off + 1) (by omega)]
  exact hrec 8 0 (by omega)

/-! ## Loop Accesses & Loop Execution -/

private def loopAccesses (a : Args) : Nat → Nat → List DataAccess
  | _, 0 => []
  | k, rem + 1 => [⟨false, addr (a.bits + k / 8), 1⟩] ++ loopAccesses a (k + 1) rem

private theorem loopAccesses_within (a : Args) (n : Nat) (hfit : Fits a.bits (byteLen n)) :
    ∀ rem k, k + rem = n → ∀ acc ∈ loopAccesses a k rem,
      acc.write = false ∧ ∀ p ∈ acc.addresses, Within a.bits (byteLen n) p
  | 0, _, _, acc, hacc => by simp [loopAccesses] at hacc
  | rem + 1, k, hsum, acc, hacc => by
    simp only [loopAccesses, List.cons_append, List.nil_append, List.mem_cons] at hacc
    rcases hacc with rfl | hrec
    · refine ⟨rfl, fun p hp => ?_⟩
      simp only [DataAccess.addresses, List.range_one, List.map_cons, List.map_nil,
        List.mem_singleton] at hp
      subst hp
      have hdiv : k / 8 < byteLen n := bit_lt_byteLen (by omega)
      have hfitk : a.bits + k / 8 < 2 ^ 64 := by unfold Fits at hfit; omega
      have hto : (addr (a.bits + k / 8) + 0#64).toNat = a.bits + k / 8 := by
        simp only [addr, BitVec.add_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfitk]
      exact ⟨by rw [hto]; omega, by rw [hto]; omega⟩
    · exact loopAccesses_within a n hfit rem (k + 1) (by omega) acc hrec

private structure LoopState (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (k : Nat) (s : CPU) : Prop where
  pc : s.pc = e.base + BitVec.ofNat 64 6
  mem : s.mem = e.cpu.mem
  a0 : s.reg 10#5 = addr a.bits
  a1 : s.reg 11#5 = BitVec.ofNat 64 (u64At m a.length)
  a2 : s.reg 12#5 = addr a.out
  a3 : s.reg 13#5 = BitVec.ofNat 64 (setBitCount m a.bits k)
  a4 : s.reg 14#5 = BitVec.ofNat 64 k
  keep : ∀ r : Reg, r ≠ 10#5 → r ≠ 11#5 → r ≠ 12#5 → r ≠ 13#5 →
    r ≠ 14#5 → r ≠ 15#5 → r ≠ 16#5 → s.reg r = e.cpu.reg r

private theorem run_loop (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hText : e.textBytes = bytes0.size)
    (himg : ∀ p, Within e.base.toNat 44 p → e.canRead p 1 = true)
    (hload0 : Loaded e.base e.cpu)
    (hMem : ∀ p, e.cpu.mem p = m p)
    (hOutWin : RAMWindow (addr a.out) 8)
    (hOutAl : (addr a.out).toNat % 8 = 0)
    (hOutApart : ∀ p, Within a.out 8 p → ¬image e p)
    (hRa : (e.cpu.reg 1#5).toNat % 2 = 0)
    (hBitsWin : ∀ j < byteLen (u64At m a.length), RAMWindow (addr (a.bits + j)) 1)
    (hBitsCr : ∀ j < byteLen (u64At m a.length), canReadSpan e.canRead (addr (a.bits + j)) 1 = true)
    (hent : spec.entry m a) :
    ∀ rem k m_cur s, k + rem = u64At m a.length →
      StateAgrees e.canRead m_cur s → ScalarBoard m_cur → LoopState e m a k s →
      ∃ fSail fCpu evs, SailWalk e.canRead m_cur s fSail fCpu evs ∧
        fCpu.pc = e.cpu.reg 1#5 ∧
        fCpu.reg 10#5 = 0#64 ∧
        (∀ r : Reg, r ≠ 10#5 → r ≠ 11#5 → r ≠ 12#5 → r ≠ 13#5 →
          r ≠ 14#5 → r ≠ 15#5 → r ≠ 16#5 → fCpu.reg r = e.cpu.reg r) ∧
        fCpu.mem = store64Mem e.cpu.mem (addr a.out)
          (BitVec.ofNat 64 (setBitCount m a.bits (u64At m a.length))) ∧
        evs.length = 10 * rem + 4 ∧
        evs.flatMap Event.accesses = loopAccesses a k rem ++ [⟨true, addr a.out, 8⟩] ∧
        (∀ ev ∈ evs, ev.target = none) ∧
        (∀ ev ∈ evs, ev.sp = e.cpu.reg 2#5)
  | 0, k, m_cur, s, hsum, hag, hbd, hs => by
    have hk_eq : k = u64At m a.length := by omega
    have hn63 : u64At m a.length < 2 ^ 63 := hent.2.2.1
    have hk64 : k < 2 ^ 64 := by omega
    have hn64 : u64At m a.length < 2 ^ 64 := by omega
    have hFitOut : Fits a.out 8 := hent.2.2.2.2.2.1
    have hload_s : Loaded e.base s := ⟨hload0.1, hload0.2.1, fun i hi => by rw [hs.mem]; exact hload0.2.2 i hi⟩
    -- i3: bgeu a4, a1, +30 (taken -> 36)
    obtain ⟨m1, hstep3, hag1, hbd1⟩ := step_3 m_cur s e.base hag hbd hload_s himg hs.pc
    obtain ⟨s1, hs1_eq⟩ : ∃ s1 : CPU, s1 = cpuStep s i3 := ⟨_, rfl⟩
    rw [← hs1_eq] at hag1
    have hge : (s.reg 11#5).toNat ≤ (s.reg 14#5).toNat := by
      rw [hs.a1, hs.a4, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hn64, Nat.mod_eq_of_lt hk64, hk_eq]
    have hpc1 : s1.pc = e.base + BitVec.ofNat 64 36 := by
      rw [hs1_eq, cpuStep_i3]; simp only [hge, ↓reduceIte]
      rw [hs.pc, BitVec.add_assoc]; rfl
    have hmem1 : s1.mem = e.cpu.mem := by rw [hs1_eq, cpuStep_i3]; exact hs.mem
    have hload1 : Loaded e.base s1 := loaded_of_mem_eq hload0 hmem1
    have ha2_1 : s1.reg 12#5 = addr a.out := by
      rw [hs1_eq, cpuStep_i3]; change s.reg 12#5 = _; exact hs.a2
    have ha3_1 : s1.reg 13#5 = BitVec.ofNat 64 (setBitCount m a.bits (u64At m a.length)) := by
      rw [hs1_eq, cpuStep_i3]; change s.reg 13#5 = _; rw [hs.a3, hk_eq]
    have hkeep1 : ∀ r : Reg, r ≠ 10#5 → r ≠ 11#5 → r ≠ 12#5 → r ≠ 13#5 →
        r ≠ 14#5 → r ≠ 15#5 → r ≠ 16#5 → s1.reg r = e.cpu.reg r := by
      intro r h10 h11 h12 h13 h14 h15 h16
      rw [hs1_eq, cpuStep_i3]; change s.reg r = _; exact hs.keep r h10 h11 h12 h13 h14 h15 h16
    -- i13: c.sd a3, 0(a2)
    obtain ⟨m2, hstep13, hag2, hbd2⟩ := step_13 m1 s1 e.base hag1 hbd1 hload1 himg hpc1
      (ha2_1 ▸ hOutWin) (ha2_1 ▸ hOutAl)
    obtain ⟨s2, hs2_eq⟩ : ∃ s2 : CPU, s2 = cpuStep s1 i13 := ⟨_, rfl⟩
    rw [← hs2_eq] at hag2
    have hpc2 : s2.pc = e.base + BitVec.ofNat 64 38 := by
      rw [hs2_eq, cpuStep_i13, cpuAdvance_pc, hpc1, BitVec.add_assoc]; rfl
    have hmem2 : s2.mem = store64Mem e.cpu.mem (addr a.out)
        (BitVec.ofNat 64 (setBitCount m a.bits (u64At m a.length))) := by
      rw [hs2_eq, cpuStep_i13, hmem1, ha2_1, ha3_1]
    have hload2 : Loaded e.base s2 := by
      refine ⟨hload0.1, hload0.2.1, fun i hi => ?_⟩
      rw [hmem2]
      have hnw : ¬Within a.out 8 (e.base + BitVec.ofNat 64 i) := by
        intro hw
        apply hOutApart _ hw
        change Within e.base.toNat e.textBytes (e.base + BitVec.ofNat 64 i)
        have hwinP := hload0.1; unfold RAMWindow at hwinP
        have hlt : i < 2 ^ 64 := by rw [bytes0_size] at hi; omega
        have hsum2 : e.base.toNat + i < 2 ^ 64 := by rw [bytes0_size] at hi; omega
        have heq : (e.base + BitVec.ofNat 64 i).toNat = e.base.toNat + i := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hsum2]
        unfold Within; rw [heq, hText]; omega
      rw [store64Mem_outside e.cpu.mem a.out _ hFitOut _ hnw]
      exact hload0.2.2 i hi
    have hkeep2 : ∀ r : Reg, r ≠ 10#5 → r ≠ 11#5 → r ≠ 12#5 → r ≠ 13#5 →
        r ≠ 14#5 → r ≠ 15#5 → r ≠ 16#5 → s2.reg r = e.cpu.reg r := by
      intro r h10 h11 h12 h13 h14 h15 h16
      rw [hs2_eq, cpuStep_i13_reg]; exact hkeep1 r h10 h11 h12 h13 h14 h15 h16
    -- i14: c.li a0, 0
    obtain ⟨m3, hstep14, hag3, hbd3⟩ := step_14 m2 s2 e.base hag2 hbd2 hload2 himg hpc2
    obtain ⟨s3, hs3_eq⟩ : ∃ s3 : CPU, s3 = cpuStep s2 i14 := ⟨_, rfl⟩
    rw [← hs3_eq] at hag3
    have hpc3 : s3.pc = e.base + BitVec.ofNat 64 40 := by
      rw [hs3_eq, cpuStep_i14, writeRegCpu_pc, cpuAdvance_pc, hpc2, BitVec.add_assoc]; rfl
    have hkeep3 : ∀ r : Reg, r ≠ 10#5 → r ≠ 11#5 → r ≠ 12#5 → r ≠ 13#5 →
        r ≠ 14#5 → r ≠ 15#5 → r ≠ 16#5 → s3.reg r = e.cpu.reg r := by
      intro r h10 h11 h12 h13 h14 h15 h16
      rw [hs3_eq, cpuStep_i14, reg_writeRegCpu_ne h10, cpuAdvance_reg]
      exact hkeep2 r h10 h11 h12 h13 h14 h15 h16
    have hra3 : (s3.reg 1#5).toNat % 2 = 0 := by
      rw [hkeep3 1#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact hRa
    have hmem3 : s3.mem = s2.mem := by rw [hs3_eq, cpuStep_i14, writeRegCpu_mem, cpuAdvance_mem]
    have hload3 : Loaded e.base s3 := ⟨hload2.1, hload2.2.1, fun i hi => by rw [hmem3]; exact hload2.2.2 i hi⟩
    -- i15: c.jr ra
    obtain ⟨m4, hstep15, hag4, _⟩ := step_15 m3 s3 e.base hag3 hbd3 hload3 himg hpc3 hra3
    obtain ⟨s4, hs4_eq⟩ : ∃ s4 : CPU, s4 = cpuStep s3 i15 := ⟨_, rfl⟩
    rw [← hs4_eq] at hag4
    let evs : List Event :=
      [⟨s.pc, s.reg 2#5, dataAccessesAt s i3, none⟩,
       ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 i13, none⟩,
       ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 i14, none⟩,
       ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 i15, none⟩]
    have hwalk : SailWalk e.canRead m_cur s m4 s4 evs :=
      .step (by decide) hstep3 hs1_eq hag1
        (.step (by decide) hstep13 hs2_eq hag2
          (.step (by decide) hstep14 hs3_eq hag3
            (.last (by decide) hstep15 hs4_eq hag4)))
    refine ⟨m4, s4, evs, hwalk, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hs4_eq, cpuStep_i15]
      exact hkeep3 1#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · rw [hs4_eq, cpuStep_i15]; change s3.reg 10#5 = 0#64
      rw [hs3_eq, cpuStep_i14, reg_writeRegCpu_self _ (by decide)]
    · intro r h10 h11 h12 h13 h14 h15 h16
      rw [hs4_eq, cpuStep_i15]; exact hkeep3 r h10 h11 h12 h13 h14 h15 h16
    · rw [hs4_eq, cpuStep_i15]; change s3.mem = _
      rw [hs3_eq, cpuStep_i14]; exact hmem2
    · rfl
    · dsimp only [evs]
      have ha3_acc : dataAccessesAt s i3 = [] := rfl
      have ha13_acc : dataAccessesAt s1 i13 = [⟨true, addr a.out, 8⟩] := by
        simp [dataAccessesAt, ha2_1]
      have ha14_acc : dataAccessesAt s2 i14 = [] := rfl
      have ha15_acc : dataAccessesAt s3 i15 = [] := rfl
      simp [loopAccesses, ha3_acc, ha13_acc, ha14_acc, ha15_acc]
    · intro ev hev
      simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl <;> rfl
    · intro ev hev
      simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl
      · exact hs.keep 2#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact hkeep1 2#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact hkeep2 2#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact hkeep3 2#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  | rem + 1, k, m_cur, s, hsum, hag, hbd, hs => by
    have hn63 : u64At m a.length < 2 ^ 63 := hent.2.2.1
    have hklt : k < u64At m a.length := by omega
    have hk64 : k < 2 ^ 64 := by omega
    have hn64 : u64At m a.length < 2 ^ 64 := by omega
    have hdiv : k / 8 < byteLen (u64At m a.length) := bit_lt_byteLen hklt
    have hfitBits : Fits a.bits (byteLen (u64At m a.length)) := hent.2.2.2.1
    have hbits_fit : a.bits + k / 8 < 2 ^ 64 := by unfold Fits at hfitBits; omega
    have hload_s : Loaded e.base s := ⟨hload0.1, hload0.2.1, fun i hi => by rw [hs.mem]; exact hload0.2.2 i hi⟩
    -- i3: bgeu a4, a1, +30 (not taken)
    obtain ⟨m1, hstep3, hag1, hbd1⟩ := step_3 m_cur s e.base hag hbd hload_s himg hs.pc
    obtain ⟨s1, hs1_eq⟩ : ∃ s1 : CPU, s1 = cpuStep s i3 := ⟨_, rfl⟩
    rw [← hs1_eq] at hag1
    have hnot_ge : ¬((s.reg 11#5).toNat ≤ (s.reg 14#5).toNat) := by
      rw [hs.a1, hs.a4, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hn64, Nat.mod_eq_of_lt hk64]
      omega
    have hpc1 : s1.pc = e.base + BitVec.ofNat 64 10 := by
      rw [hs1_eq, cpuStep_i3]; simp only [hnot_ge, ↓reduceIte]
      rw [hs.pc, BitVec.add_assoc]; rfl
    have hmem1 : s1.mem = e.cpu.mem := by rw [hs1_eq, cpuStep_i3]; exact hs.mem
    have hload1 : Loaded e.base s1 := loaded_of_mem_eq hload0 hmem1
    -- i4: srli a5, a4, 3
    obtain ⟨m2, hstep4, hag2, hbd2⟩ := step_4 m1 s1 e.base hag1 hbd1 hload1 himg hpc1
    obtain ⟨s2, hs2_eq⟩ : ∃ s2 : CPU, s2 = cpuStep s1 i4 := ⟨_, rfl⟩
    rw [← hs2_eq] at hag2
    have hpc2 : s2.pc = e.base + BitVec.ofNat 64 14 := by
      rw [hs2_eq, cpuStep_i4, writeRegCpu_pc, cpuAdvance_pc, hpc1, BitVec.add_assoc]; rfl
    have hmem2 : s2.mem = e.cpu.mem := by rw [hs2_eq, cpuStep_i4, writeRegCpu_mem, cpuAdvance_mem]; exact hmem1
    have hload2 : Loaded e.base s2 := loaded_of_mem_eq hload0 hmem2
    have ha0_2 : s2.reg 10#5 = addr a.bits := by
      rw [hs2_eq, cpuStep_i4, reg_writeRegCpu_ne (by decide), cpuAdvance_reg, hs1_eq, cpuStep_i3]
      change s.reg 10#5 = _; exact hs.a0
    have ha5_2 : s2.reg 15#5 = BitVec.ofNat 64 (k / 8) := by
      rw [hs2_eq, cpuStep_i4, reg_writeRegCpu_self _ (by decide), hs1_eq, cpuStep_i3]
      change s.reg 14#5 >>> 3 = _
      rw [hs.a4, ushiftRight3_ofNat hk64]
    -- i5: c.add a5, a0
    obtain ⟨m3, hstep5, hag3, hbd3⟩ := step_5 m2 s2 e.base hag2 hbd2 hload2 himg hpc2
    obtain ⟨s3, hs3_eq⟩ : ∃ s3 : CPU, s3 = cpuStep s2 i5 := ⟨_, rfl⟩
    rw [← hs3_eq] at hag3
    have hpc3 : s3.pc = e.base + BitVec.ofNat 64 16 := by
      rw [hs3_eq, cpuStep_i5, writeRegCpu_pc, cpuAdvance_pc, hpc2, BitVec.add_assoc]; rfl
    have hmem3 : s3.mem = e.cpu.mem := by rw [hs3_eq, cpuStep_i5, writeRegCpu_mem, cpuAdvance_mem]; exact hmem2
    have hload3 : Loaded e.base s3 := loaded_of_mem_eq hload0 hmem3
    have ha5_3 : s3.reg 15#5 = addr (a.bits + k / 8) := by
      rw [hs3_eq, cpuStep_i5, reg_writeRegCpu_self _ (by decide), ha5_2, ha0_2,
        BitVec.add_comm, addr_add_nat_eq hbits_fit]
    -- i6: lbu a5, 0(a5)
    obtain ⟨m4, hstep6, hag4, hbd4⟩ := step_6 m3 s3 e.base hag3 hbd3 hload3 himg hpc3
      (ha5_3 ▸ hBitsWin (k / 8) hdiv) (ha5_3 ▸ hBitsCr (k / 8) hdiv)
    obtain ⟨s4, hs4_eq⟩ : ∃ s4 : CPU, s4 = cpuStep s3 i6 := ⟨_, rfl⟩
    rw [← hs4_eq] at hag4
    have hpc4 : s4.pc = e.base + BitVec.ofNat 64 20 := by
      rw [hs4_eq, cpuStep_i6, writeRegCpu_pc, cpuAdvance_pc, hpc3, BitVec.add_assoc]; rfl
    have hmem4 : s4.mem = e.cpu.mem := by rw [hs4_eq, cpuStep_i6, writeRegCpu_mem, cpuAdvance_mem]; exact hmem3
    have hload4 : Loaded e.base s4 := loaded_of_mem_eq hload0 hmem4
    have ha5_4 : s4.reg 15#5 = (m (addr (a.bits + k / 8))).zeroExtend 64 := by
      rw [hs4_eq, cpuStep_i6, reg_writeRegCpu_self _ (by decide), hmem3, ha5_3,
        hMem (addr (a.bits + k / 8))]
    have ha4_4 : s4.reg 14#5 = BitVec.ofNat 64 k := by
      rw [hs4_eq, cpuStep_i6, reg_writeRegCpu_ne (by decide), cpuAdvance_reg]
      rw [hs3_eq, cpuStep_i5, reg_writeRegCpu_ne (by decide), cpuAdvance_reg]
      rw [hs2_eq, cpuStep_i4, reg_writeRegCpu_ne (by decide), cpuAdvance_reg]
      rw [hs1_eq, cpuStep_i3]; change s.reg 14#5 = _; exact hs.a4
    -- i7: andi a6, a4, 7
    obtain ⟨m5, hstep7, hag5, hbd5⟩ := step_7 m4 s4 e.base hag4 hbd4 hload4 himg hpc4
    obtain ⟨s5, hs5_eq⟩ : ∃ s5 : CPU, s5 = cpuStep s4 i7 := ⟨_, rfl⟩
    rw [← hs5_eq] at hag5
    have hpc5 : s5.pc = e.base + BitVec.ofNat 64 24 := by
      rw [hs5_eq, cpuStep_i7, writeRegCpu_pc, cpuAdvance_pc, hpc4, BitVec.add_assoc]; rfl
    have hmem5 : s5.mem = e.cpu.mem := by rw [hs5_eq, cpuStep_i7, writeRegCpu_mem, cpuAdvance_mem]; exact hmem4
    have hload5 : Loaded e.base s5 := loaded_of_mem_eq hload0 hmem5
    have ha5_5 : s5.reg 15#5 = (m (addr (a.bits + k / 8))).zeroExtend 64 := by
      rw [hs5_eq, cpuStep_i7, reg_writeRegCpu_ne (by decide), cpuAdvance_reg]; exact ha5_4
    have ha6_5 : s5.reg 16#5 = BitVec.ofNat 64 (k % 8) := by
      rw [hs5_eq, cpuStep_i7, reg_writeRegCpu_self _ (by decide), ha4_4,
        and7_ofNat hk64]
    -- i8: srl a5, a5, a6
    obtain ⟨m6, hstep8, hag6, hbd6⟩ := step_8 m5 s5 e.base hag5 hbd5 hload5 himg hpc5
    obtain ⟨s6, hs6_eq⟩ : ∃ s6 : CPU, s6 = cpuStep s5 i8 := ⟨_, rfl⟩
    rw [← hs6_eq] at hag6
    have hpc6 : s6.pc = e.base + BitVec.ofNat 64 28 := by
      rw [hs6_eq, cpuStep_i8, writeRegCpu_pc, cpuAdvance_pc, hpc5, BitVec.add_assoc]; rfl
    have hmem6 : s6.mem = e.cpu.mem := by rw [hs6_eq, cpuStep_i8, writeRegCpu_mem, cpuAdvance_mem]; exact hmem5
    have hload6 : Loaded e.base s6 := loaded_of_mem_eq hload0 hmem6
    have ha5_6 : s6.reg 15#5 =
        (m (addr (a.bits + k / 8))).zeroExtend 64 >>> ((BitVec.ofNat 64 (k % 8)).setWidth 6).toNat := by
      rw [hs6_eq, cpuStep_i8, reg_writeRegCpu_self _ (by decide), ha5_5, ha6_5]
    -- i9: c.andi a5, 1
    obtain ⟨m7, hstep9, hag7, hbd7⟩ := step_9 m6 s6 e.base hag6 hbd6 hload6 himg hpc6
    obtain ⟨s7, hs7_eq⟩ : ∃ s7 : CPU, s7 = cpuStep s6 i9 := ⟨_, rfl⟩
    rw [← hs7_eq] at hag7
    have hpc7 : s7.pc = e.base + BitVec.ofNat 64 30 := by
      rw [hs7_eq, cpuStep_i9, writeRegCpu_pc, cpuAdvance_pc, hpc6, BitVec.add_assoc]; rfl
    have hmem7 : s7.mem = e.cpu.mem := by rw [hs7_eq, cpuStep_i9, writeRegCpu_mem, cpuAdvance_mem]; exact hmem6
    have hload7 : Loaded e.base s7 := loaded_of_mem_eq hload0 hmem7
    have ha5_7 : s7.reg 15#5 =
        BitVec.ofNat 64 ((m (addr (a.bits + k / 8))).getLsbD (k % 8)).toNat := by
      rw [hs7_eq, cpuStep_i9, reg_writeRegCpu_self _ (by decide), ha5_6]
      exact bit_val_eq _ (k % 8) (Nat.mod_lt _ (by decide))
    have ha3_7 : s7.reg 13#5 = BitVec.ofNat 64 (setBitCount m a.bits k) := by
      rw [hs7_eq, cpuStep_i9, reg_writeRegCpu_ne (by decide), cpuAdvance_reg]
      rw [hs6_eq, cpuStep_i8, reg_writeRegCpu_ne (by decide), cpuAdvance_reg]
      rw [hs5_eq, cpuStep_i7, reg_writeRegCpu_ne (by decide), cpuAdvance_reg]
      rw [hs4_eq, cpuStep_i6, reg_writeRegCpu_ne (by decide), cpuAdvance_reg]
      rw [hs3_eq, cpuStep_i5, reg_writeRegCpu_ne (by decide), cpuAdvance_reg]
      rw [hs2_eq, cpuStep_i4, reg_writeRegCpu_ne (by decide), cpuAdvance_reg]
      rw [hs1_eq, cpuStep_i3]; change s.reg 13#5 = _; exact hs.a3
    -- i10: c.add a3, a5
    obtain ⟨m8, hstep10, hag8, hbd8⟩ := step_10 m7 s7 e.base hag7 hbd7 hload7 himg hpc7
    obtain ⟨s8, hs8_eq⟩ : ∃ s8 : CPU, s8 = cpuStep s7 i10 := ⟨_, rfl⟩
    rw [← hs8_eq] at hag8
    have hpc8 : s8.pc = e.base + BitVec.ofNat 64 32 := by
      rw [hs8_eq, cpuStep_i10, writeRegCpu_pc, cpuAdvance_pc, hpc7, BitVec.add_assoc]; rfl
    have hmem8 : s8.mem = e.cpu.mem := by rw [hs8_eq, cpuStep_i10, writeRegCpu_mem, cpuAdvance_mem]; exact hmem7
    have hload8 : Loaded e.base s8 := loaded_of_mem_eq hload0 hmem8
    have ha3_8 : s8.reg 13#5 = BitVec.ofNat 64 (setBitCount m a.bits (k + 1)) := by
      rw [hs8_eq, cpuStep_i10, reg_writeRegCpu_self _ (by decide), ha3_7, ha5_7,
        setBitCount_succ]
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add, BitVec.toNat_ofNat]
    have ha4_8 : s8.reg 14#5 = BitVec.ofNat 64 k := by
      rw [hs8_eq, cpuStep_i10, reg_writeRegCpu_ne (by decide), cpuAdvance_reg]
      rw [hs7_eq, cpuStep_i9, reg_writeRegCpu_ne (by decide), cpuAdvance_reg]
      rw [hs6_eq, cpuStep_i8, reg_writeRegCpu_ne (by decide), cpuAdvance_reg]
      rw [hs5_eq, cpuStep_i7, reg_writeRegCpu_ne (by decide), cpuAdvance_reg]
      exact ha4_4
    -- i11: c.addi a4, 1
    obtain ⟨m9, hstep11, hag9, hbd9⟩ := step_11 m8 s8 e.base hag8 hbd8 hload8 himg hpc8
    obtain ⟨s9, hs9_eq⟩ : ∃ s9 : CPU, s9 = cpuStep s8 i11 := ⟨_, rfl⟩
    rw [← hs9_eq] at hag9
    have hpc9 : s9.pc = e.base + BitVec.ofNat 64 34 := by
      rw [hs9_eq, cpuStep_i11, writeRegCpu_pc, cpuAdvance_pc, hpc8, BitVec.add_assoc]; rfl
    have hmem9 : s9.mem = e.cpu.mem := by rw [hs9_eq, cpuStep_i11, writeRegCpu_mem, cpuAdvance_mem]; exact hmem8
    have hload9 : Loaded e.base s9 := loaded_of_mem_eq hload0 hmem9
    have ha4_9 : s9.reg 14#5 = BitVec.ofNat 64 (k + 1) := by
      rw [hs9_eq, cpuStep_i11, reg_writeRegCpu_self _ (by decide), ha4_8]
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
    -- i12: c.j -28
    obtain ⟨m10, hstep12, hag10, hbd10⟩ := step_12 m9 s9 e.base hag9 hbd9 hload9 himg hpc9
    obtain ⟨s10, hs10_eq⟩ : ∃ s10 : CPU, s10 = cpuStep s9 i12 := ⟨_, rfl⟩
    rw [← hs10_eq] at hag10
    have hloop_next : LoopState e m a (k + 1) s10 :=
      { pc := by rw [hs10_eq, cpuStep_i12_pc, hpc9, BitVec.add_assoc]; rfl
        mem := by rw [hs10_eq, cpuStep_i12_mem]; exact hmem9
        a0 := by
          rw [hs10_eq, cpuStep_i12_reg]
          rw [hs9_eq, cpuStep_i11, reg_writeRegCpu_ne (by decide), cpuAdvance_reg]
          rw [hs8_eq, cpuStep_i10, reg_writeRegCpu_ne (by decide), cpuAdvance_reg]
          rw [hs7_eq, cpuStep_i9, reg_writeRegCpu_ne (by decide), cpuAdvance_reg]
          rw [hs6_eq, cpuStep_i8, reg_writeRegCpu_ne (by decide), cpuAdvance_reg]
          rw [hs5_eq, cpuStep_i7, reg_writeRegCpu_ne (by decide), cpuAdvance_reg]
          rw [hs4_eq, cpuStep_i6, reg_writeRegCpu_ne (by decide), cpuAdvance_reg]
          rw [hs3_eq, cpuStep_i5, reg_writeRegCpu_ne (by decide), cpuAdvance_reg]
          exact ha0_2
        a1 := by
          rw [hs10_eq, cpuStep_i12_reg]
          rw [hs9_eq, cpuStep_i11, reg_writeRegCpu_ne (by decide), cpuAdvance_reg]
          rw [hs8_eq, cpuStep_i10, reg_writeRegCpu_ne (by decide), cpuAdvance_reg]
          rw [hs7_eq, cpuStep_i9, reg_writeRegCpu_ne (by decide), cpuAdvance_reg]
          rw [hs6_eq, cpuStep_i8, reg_writeRegCpu_ne (by decide), cpuAdvance_reg]
          rw [hs5_eq, cpuStep_i7, reg_writeRegCpu_ne (by decide), cpuAdvance_reg]
          rw [hs4_eq, cpuStep_i6, reg_writeRegCpu_ne (by decide), cpuAdvance_reg]
          rw [hs3_eq, cpuStep_i5, reg_writeRegCpu_ne (by decide), cpuAdvance_reg]
          rw [hs2_eq, cpuStep_i4, reg_writeRegCpu_ne (by decide), cpuAdvance_reg]
          rw [hs1_eq, cpuStep_i3]; change s.reg 11#5 = _; exact hs.a1
        a2 := by
          rw [hs10_eq, cpuStep_i12_reg]
          rw [hs9_eq, cpuStep_i11, reg_writeRegCpu_ne (by decide), cpuAdvance_reg]
          rw [hs8_eq, cpuStep_i10, reg_writeRegCpu_ne (by decide), cpuAdvance_reg]
          rw [hs7_eq, cpuStep_i9, reg_writeRegCpu_ne (by decide), cpuAdvance_reg]
          rw [hs6_eq, cpuStep_i8, reg_writeRegCpu_ne (by decide), cpuAdvance_reg]
          rw [hs5_eq, cpuStep_i7, reg_writeRegCpu_ne (by decide), cpuAdvance_reg]
          rw [hs4_eq, cpuStep_i6, reg_writeRegCpu_ne (by decide), cpuAdvance_reg]
          rw [hs3_eq, cpuStep_i5, reg_writeRegCpu_ne (by decide), cpuAdvance_reg]
          rw [hs2_eq, cpuStep_i4, reg_writeRegCpu_ne (by decide), cpuAdvance_reg]
          rw [hs1_eq, cpuStep_i3]; change s.reg 12#5 = _; exact hs.a2
        a3 := by
          rw [hs10_eq, cpuStep_i12_reg]
          rw [hs9_eq, cpuStep_i11, reg_writeRegCpu_ne (by decide), cpuAdvance_reg]
          exact ha3_8
        a4 := by
          rw [hs10_eq, cpuStep_i12_reg]
          exact ha4_9
        keep := fun r h10 h11 h12 h13 h14 h15 h16 => by
          rw [hs10_eq, cpuStep_i12_reg]
          rw [hs9_eq, cpuStep_i11, reg_writeRegCpu_ne h14, cpuAdvance_reg]
          rw [hs8_eq, cpuStep_i10, reg_writeRegCpu_ne h13, cpuAdvance_reg]
          rw [hs7_eq, cpuStep_i9, reg_writeRegCpu_ne h15, cpuAdvance_reg]
          rw [hs6_eq, cpuStep_i8, reg_writeRegCpu_ne h15, cpuAdvance_reg]
          rw [hs5_eq, cpuStep_i7, reg_writeRegCpu_ne h16, cpuAdvance_reg]
          rw [hs4_eq, cpuStep_i6, reg_writeRegCpu_ne h15, cpuAdvance_reg]
          rw [hs3_eq, cpuStep_i5, reg_writeRegCpu_ne h15, cpuAdvance_reg]
          rw [hs2_eq, cpuStep_i4, reg_writeRegCpu_ne h15, cpuAdvance_reg]
          rw [hs1_eq, cpuStep_i3]; change s.reg r = _; exact hs.keep r h10 h11 h12 h13 h14 h15 h16 }
    obtain ⟨fSail, fCpu, evs_tail, hwalk_tail, hpc_f, ha0_f, hkeep_f, hmem_f, hlen_tail,
      hacc_tail, htg_tail, hsp_tail⟩ :=
      run_loop e m a hText himg hload0 hMem hOutWin hOutAl hOutApart hRa hBitsWin hBitsCr hent
        rem (k + 1) m10 s10 (by omega) hag10 hbd10 hloop_next
    let iterEvs : List Event :=
      [⟨s.pc, s.reg 2#5, dataAccessesAt s i3, none⟩,
       ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 i4, none⟩,
       ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 i5, none⟩,
       ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 i6, none⟩,
       ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 i7, none⟩,
       ⟨s5.pc, s5.reg 2#5, dataAccessesAt s5 i8, none⟩,
       ⟨s6.pc, s6.reg 2#5, dataAccessesAt s6 i9, none⟩,
       ⟨s7.pc, s7.reg 2#5, dataAccessesAt s7 i10, none⟩,
       ⟨s8.pc, s8.reg 2#5, dataAccessesAt s8 i11, none⟩,
       ⟨s9.pc, s9.reg 2#5, dataAccessesAt s9 i12, none⟩]
    have hwalk : SailWalk e.canRead m_cur s fSail fCpu (iterEvs ++ evs_tail) :=
      .step (by decide) hstep3 hs1_eq hag1
        (.step (by decide) hstep4 hs2_eq hag2
          (.step (by decide) hstep5 hs3_eq hag3
            (.step (by decide) hstep6 hs4_eq hag4
              (.step (by decide) hstep7 hs5_eq hag5
                (.step (by decide) hstep8 hs6_eq hag6
                  (.step (by decide) hstep9 hs7_eq hag7
                    (.step (by decide) hstep10 hs8_eq hag8
                      (.step (by decide) hstep11 hs9_eq hag9
                        (.step (by decide) hstep12 hs10_eq hag10 hwalk_tail)))))))))
    refine ⟨fSail, fCpu, iterEvs ++ evs_tail, hwalk, hpc_f, ha0_f, hkeep_f, hmem_f, ?_, ?_, ?_, ?_⟩
    · rw [List.length_append, hlen_tail]; change 10 + (10 * rem + 4) = 10 * (rem + 1) + 4; omega
    · rw [List.flatMap_append, hacc_tail]
      have hiter_acc : iterEvs.flatMap Event.accesses = [⟨false, addr (a.bits + k / 8), 1⟩] := by
        dsimp only [iterEvs]
        simp [dataAccessesAt, ha5_3]
      rw [hiter_acc]
      simp [loopAccesses]
    · intro ev hev
      rw [List.mem_append] at hev
      rcases hev with hhead | htail
      · dsimp only [iterEvs] at hhead
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hhead
        rcases hhead with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      · exact htg_tail ev htail
    · intro ev hev
      rw [List.mem_append] at hev
      rcases hev with hhead | htail
      · dsimp only [iterEvs] at hhead
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hhead
        rcases hhead with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hs.keep 2#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · rw [hs1_eq, cpuStep_i3]; change s.reg 2#5 = _
          exact hs.keep 2#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · rw [hs2_eq, cpuStep_i4, reg_writeRegCpu_ne (r := 2#5) (w := 15#5) (by decide), cpuAdvance_reg, hs1_eq, cpuStep_i3]
          change s.reg 2#5 = _; exact hs.keep 2#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · rw [hs3_eq, cpuStep_i5, reg_writeRegCpu_ne (r := 2#5) (w := 15#5) (by decide), cpuAdvance_reg,
            hs2_eq, cpuStep_i4, reg_writeRegCpu_ne (r := 2#5) (w := 15#5) (by decide), cpuAdvance_reg, hs1_eq, cpuStep_i3]
          change s.reg 2#5 = _; exact hs.keep 2#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · rw [hs4_eq, cpuStep_i6, reg_writeRegCpu_ne (r := 2#5) (w := 15#5) (by decide), cpuAdvance_reg,
            hs3_eq, cpuStep_i5, reg_writeRegCpu_ne (r := 2#5) (w := 15#5) (by decide), cpuAdvance_reg,
            hs2_eq, cpuStep_i4, reg_writeRegCpu_ne (r := 2#5) (w := 15#5) (by decide), cpuAdvance_reg, hs1_eq, cpuStep_i3]
          change s.reg 2#5 = _; exact hs.keep 2#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · rw [hs5_eq, cpuStep_i7, reg_writeRegCpu_ne (r := 2#5) (w := 16#5) (by decide), cpuAdvance_reg,
            hs4_eq, cpuStep_i6, reg_writeRegCpu_ne (r := 2#5) (w := 15#5) (by decide), cpuAdvance_reg,
            hs3_eq, cpuStep_i5, reg_writeRegCpu_ne (r := 2#5) (w := 15#5) (by decide), cpuAdvance_reg,
            hs2_eq, cpuStep_i4, reg_writeRegCpu_ne (r := 2#5) (w := 15#5) (by decide), cpuAdvance_reg, hs1_eq, cpuStep_i3]
          change s.reg 2#5 = _; exact hs.keep 2#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · rw [hs6_eq, cpuStep_i8, reg_writeRegCpu_ne (r := 2#5) (w := 15#5) (by decide), cpuAdvance_reg,
            hs5_eq, cpuStep_i7, reg_writeRegCpu_ne (r := 2#5) (w := 16#5) (by decide), cpuAdvance_reg,
            hs4_eq, cpuStep_i6, reg_writeRegCpu_ne (r := 2#5) (w := 15#5) (by decide), cpuAdvance_reg,
            hs3_eq, cpuStep_i5, reg_writeRegCpu_ne (r := 2#5) (w := 15#5) (by decide), cpuAdvance_reg,
            hs2_eq, cpuStep_i4, reg_writeRegCpu_ne (r := 2#5) (w := 15#5) (by decide), cpuAdvance_reg, hs1_eq, cpuStep_i3]
          change s.reg 2#5 = _; exact hs.keep 2#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · rw [hs7_eq, cpuStep_i9, reg_writeRegCpu_ne (r := 2#5) (w := 15#5) (by decide), cpuAdvance_reg,
            hs6_eq, cpuStep_i8, reg_writeRegCpu_ne (r := 2#5) (w := 15#5) (by decide), cpuAdvance_reg,
            hs5_eq, cpuStep_i7, reg_writeRegCpu_ne (r := 2#5) (w := 16#5) (by decide), cpuAdvance_reg,
            hs4_eq, cpuStep_i6, reg_writeRegCpu_ne (r := 2#5) (w := 15#5) (by decide), cpuAdvance_reg,
            hs3_eq, cpuStep_i5, reg_writeRegCpu_ne (r := 2#5) (w := 15#5) (by decide), cpuAdvance_reg,
            hs2_eq, cpuStep_i4, reg_writeRegCpu_ne (r := 2#5) (w := 15#5) (by decide), cpuAdvance_reg, hs1_eq, cpuStep_i3]
          change s.reg 2#5 = _; exact hs.keep 2#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · rw [hs8_eq, cpuStep_i10, reg_writeRegCpu_ne (r := 2#5) (w := 13#5) (by decide), cpuAdvance_reg,
            hs7_eq, cpuStep_i9, reg_writeRegCpu_ne (r := 2#5) (w := 15#5) (by decide), cpuAdvance_reg,
            hs6_eq, cpuStep_i8, reg_writeRegCpu_ne (r := 2#5) (w := 15#5) (by decide), cpuAdvance_reg,
            hs5_eq, cpuStep_i7, reg_writeRegCpu_ne (r := 2#5) (w := 16#5) (by decide), cpuAdvance_reg,
            hs4_eq, cpuStep_i6, reg_writeRegCpu_ne (r := 2#5) (w := 15#5) (by decide), cpuAdvance_reg,
            hs3_eq, cpuStep_i5, reg_writeRegCpu_ne (r := 2#5) (w := 15#5) (by decide), cpuAdvance_reg,
            hs2_eq, cpuStep_i4, reg_writeRegCpu_ne (r := 2#5) (w := 15#5) (by decide), cpuAdvance_reg, hs1_eq, cpuStep_i3]
          change s.reg 2#5 = _; exact hs.keep 2#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · rw [hs9_eq, cpuStep_i11, reg_writeRegCpu_ne (r := 2#5) (w := 14#5) (by decide), cpuAdvance_reg,
            hs8_eq, cpuStep_i10, reg_writeRegCpu_ne (r := 2#5) (w := 13#5) (by decide), cpuAdvance_reg,
            hs7_eq, cpuStep_i9, reg_writeRegCpu_ne (r := 2#5) (w := 15#5) (by decide), cpuAdvance_reg,
            hs6_eq, cpuStep_i8, reg_writeRegCpu_ne (r := 2#5) (w := 15#5) (by decide), cpuAdvance_reg,
            hs5_eq, cpuStep_i7, reg_writeRegCpu_ne (r := 2#5) (w := 16#5) (by decide), cpuAdvance_reg,
            hs4_eq, cpuStep_i6, reg_writeRegCpu_ne (r := 2#5) (w := 15#5) (by decide), cpuAdvance_reg,
            hs3_eq, cpuStep_i5, reg_writeRegCpu_ne (r := 2#5) (w := 15#5) (by decide), cpuAdvance_reg,
            hs2_eq, cpuStep_i4, reg_writeRegCpu_ne (r := 2#5) (w := 15#5) (by decide), cpuAdvance_reg, hs1_eq, cpuStep_i3]
          change s.reg 2#5 = _; exact hs.keep 2#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact hsp_tail ev htail

/-! ## Equivalence, PublicTrace, and Non-Vacuity Proofs -/

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.stackBound .riscv64 m a) (spec.readable m a) (spec.writable m a) e m) :
    ∃ fSail fCpu evs, SailWalk e.canRead e.sail e.cpu fSail fCpu evs ∧
      spec.Guarantees .riscv64 stepBound (stack e) m a (project e fCpu evs) ∧
      Returned e ⟨fSail, fCpu⟩ ∧
      (project e fCpu evs).reads =
        ((([⟨false, addr a.length, 8⟩] ++ loopAccesses a 0 (u64At m a.length)) : List DataAccess).flatMap
          DataAccess.addresses).filter
            (fun p => !(decide (stack e p)) && !(decide (image e p))) ∧
      (project e fCpu evs).writes =
        ((List.range 8).map fun j => addr a.out + BitVec.ofNat 64 j).filter
          (fun p => !(decide (stack e p)) && !(decide (image e p))) ∧
      (project e fCpu evs).calls = [] ∧
      (project e fCpu evs).steps = stepBound m a := by
  rcases hfix with ⟨htext, heoff, hview, hboard, hplaced, himgRead, hcrWin, _⟩
  have halignL : a.length % 8 = 0 := hent.1
  have hfitL : Fits a.length 8 := hent.2.1
  have hn63 : u64At m a.length < 2 ^ 63 := hent.2.2.1
  have hfitB : Fits a.bits (byteLen (u64At m a.length)) := hent.2.2.2.1
  have halignO : a.out % 8 = 0 := hent.2.2.2.2.1
  have hfitO : Fits a.out 8 := hent.2.2.2.2.2.1
  have hview0 : StateAgrees e.canRead e.sail e.cpu := Eq.mp hview hadm.view
  have hboard0 : ScalarBoard e.sail := Eq.mp hboard hadm.board
  have hload0 : Loaded e.base e.cpu := Eq.mp hplaced hadm.placed
  have himg0 : ∀ p, Within e.base.toNat 44 p → e.canRead p 1 = true := by
    simpa [bytes0_size] using (himgRead.symm ▸ hadm.imageRead)
  have hpc0 : e.cpu.pc = e.base + BitVec.ofNat 64 0 := by rw [hadm.pc, heoff]
  have ha0 : e.cpu.reg 10#5 = addr a.bits := by
    simpa [argsList, GetSetBitCount.argsList] using hadm.argRegs 0 (by simp [argsList, GetSetBitCount.argsList])
  have ha1 : e.cpu.reg 11#5 = addr a.length := by
    simpa [argsList, GetSetBitCount.argsList] using hadm.argRegs 1 (by simp [argsList, GetSetBitCount.argsList])
  have ha2 : e.cpu.reg 12#5 = addr a.out := by
    simpa [argsList, GetSetBitCount.argsList] using hadm.argRegs 2 (by simp [argsList, GetSetBitCount.argsList])
  have hpermL : ∀ j < 8, e.canRead (addr a.length + BitVec.ofNat 64 j) 1 = true := fun j hj =>
    hadm.readPerm _ (Or.inr (addr_within_sub hfitL (off := 0) (by decide) hj))
  have hcrL : canReadSpan e.canRead (addr a.length) 8 = true := canReadSpan_of hpermL
  have hwinL : RAMWindow (addr a.length) 8 := ramWindow_of_canRead8 e.canRead hcrWin hfitL hpermL
  have halL : (addr a.length).toNat % 8 = 0 := by
    unfold Fits at hfitL
    change (BitVec.ofNat 64 a.length).toNat % 8 = 0
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.length < 2 ^ 64)]
    exact halignL
  have hpermO : ∀ j < 8, e.canRead (addr a.out + BitVec.ofNat 64 j) 1 = true := fun j hj =>
    (hadm.writePerm _ (addr_within_sub hfitO (off := 0) (by decide) hj)).1
  have hwinO : RAMWindow (addr a.out) 8 := ramWindow_of_canRead8 e.canRead hcrWin hfitO hpermO
  have halO : (addr a.out).toNat % 8 = 0 := by
    unfold Fits at hfitO
    change (BitVec.ofNat 64 a.out).toNat % 8 = 0
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.out < 2 ^ 64)]
    exact halignO
  have hBitsCr : ∀ j < byteLen (u64At m a.length), canReadSpan e.canRead (addr (a.bits + j)) 1 = true := by
    intro j hj
    apply canReadSpan_of
    intro l hl
    have hl0 : l = 0 := by omega
    subst hl0; rw [BitVec.add_zero]
    apply hadm.readPerm
    left
    have hfitj : a.bits + j < 2 ^ 64 := by unfold Fits at hfitB; omega
    have hto : (addr (a.bits + j)).toNat = a.bits + j := by
      simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfitj]
    exact ⟨by rw [hto]; omega, by rw [hto]; omega⟩
  have hBitsWin : ∀ j < byteLen (u64At m a.length), RAMWindow (addr (a.bits + j)) 1 := fun j hj =>
    hcrWin _ (by simpa [canReadSpan] using hBitsCr j hj)
  -- Step 0: c.ld a1, 0(a1)
  obtain ⟨m1, hstep0, hag1, hbd1⟩ := step_0 e.sail e.cpu e.base hview0 hboard0 hload0 himg0 hpc0
    (ha1 ▸ hwinL) (ha1 ▸ halL) (ha1 ▸ hcrL)
  obtain ⟨s1, hs1_eq⟩ : ∃ s1 : CPU, s1 = cpuStep e.cpu i0 := ⟨_, rfl⟩
  rw [← hs1_eq] at hag1
  have hload1 : Loaded e.base s1 := ⟨hload0.1, hload0.2.1, fun i hi => by rw [hs1_eq, cpuStep_i0]; exact hload0.2.2 i hi⟩
  have hpc1 : s1.pc = e.base + BitVec.ofNat 64 2 := by
    rw [hs1_eq, cpuStep_i0, writeRegCpu_pc, cpuAdvance_pc, hpc0, BitVec.add_assoc]; rfl
  -- Step 1: c.li a3, 0
  obtain ⟨m2, hstep1, hag2, hbd2⟩ := step_1 m1 s1 e.base hag1 hbd1 hload1 himg0 hpc1
  obtain ⟨s2, hs2_eq⟩ : ∃ s2 : CPU, s2 = cpuStep s1 i1 := ⟨_, rfl⟩
  rw [← hs2_eq] at hag2
  have hload2 : Loaded e.base s2 := ⟨hload0.1, hload0.2.1, fun i hi => by rw [hs2_eq, cpuStep_i1]; exact hload1.2.2 i hi⟩
  have hpc2 : s2.pc = e.base + BitVec.ofNat 64 4 := by
    rw [hs2_eq, cpuStep_i1, writeRegCpu_pc, cpuAdvance_pc, hpc1, BitVec.add_assoc]; rfl
  -- Step 2: c.li a4, 0
  obtain ⟨m3, hstep2, hag3, hbd3⟩ := step_2 m2 s2 e.base hag2 hbd2 hload2 himg0 hpc2
  obtain ⟨s3, hs3_eq⟩ : ∃ s3 : CPU, s3 = cpuStep s2 i2 := ⟨_, rfl⟩
  rw [← hs3_eq] at hag3
  have hs3_loop : LoopState e m a 0 s3 :=
    { pc := by rw [hs3_eq, cpuStep_i2, writeRegCpu_pc, cpuAdvance_pc, hpc2, BitVec.add_assoc]; rfl
      mem := by rw [hs3_eq, cpuStep_i2, writeRegCpu_mem, cpuAdvance_mem, hs2_eq, cpuStep_i1,
                  writeRegCpu_mem, cpuAdvance_mem, hs1_eq, cpuStep_i0]; rfl
      a0 := by
        rw [hs3_eq, cpuStep_i2, reg_writeRegCpu_ne (by decide), cpuAdvance_reg,
          hs2_eq, cpuStep_i1, reg_writeRegCpu_ne (by decide), cpuAdvance_reg,
          hs1_eq, cpuStep_i0, reg_writeRegCpu_ne (by decide), cpuAdvance_reg, ha0]
      a1 := by
        rw [hs3_eq, cpuStep_i2, reg_writeRegCpu_ne (by decide), cpuAdvance_reg,
          hs2_eq, cpuStep_i1, reg_writeRegCpu_ne (by decide), cpuAdvance_reg,
          hs1_eq, cpuStep_i0, reg_writeRegCpu_self _ (by decide), ha1]
        rw [show e.cpu.mem = m from funext hadm.memory, read64Mem_eq_ofNat_u64At m a.length hfitL]
      a2 := by
        rw [hs3_eq, cpuStep_i2, reg_writeRegCpu_ne (by decide), cpuAdvance_reg,
          hs2_eq, cpuStep_i1, reg_writeRegCpu_ne (by decide), cpuAdvance_reg,
          hs1_eq, cpuStep_i0, reg_writeRegCpu_ne (by decide), cpuAdvance_reg, ha2]
      a3 := by
        rw [hs3_eq, cpuStep_i2, reg_writeRegCpu_ne (by decide), cpuAdvance_reg,
          hs2_eq, cpuStep_i1, reg_writeRegCpu_self _ (by decide), setBitCount_zero]
      a4 := by
        rw [hs3_eq, cpuStep_i2, reg_writeRegCpu_self _ (by decide)]
      keep := fun r h10 h11 h12 h13 h14 h15 h16 => by
        rw [hs3_eq, cpuStep_i2, reg_writeRegCpu_ne h14, cpuAdvance_reg,
          hs2_eq, cpuStep_i1, reg_writeRegCpu_ne h13, cpuAdvance_reg,
          hs1_eq, cpuStep_i0, reg_writeRegCpu_ne h11, cpuAdvance_reg] }
  have hOutApart : ∀ p, Within a.out 8 p → ¬image e p := fun p hw => hadm.dataApart p hw
  obtain ⟨fSail, fCpu, evs_loop, hwalk_loop, hpc_f, ha0_f, hkeep_f, hmem_f, hlen_loop,
    hacc_loop, htg_loop, hsp_loop⟩ :=
    run_loop e m a htext himg0 hload0 hadm.memory hwinO halO hOutApart hadm.raEven hBitsWin hBitsCr hent
      (u64At m a.length) 0 m3 s3 (Nat.zero_add _) hag3 hbd3 hs3_loop
  let evs : List Event :=
    [⟨e.cpu.pc, e.cpu.reg 2#5, dataAccessesAt e.cpu i0, none⟩,
     ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 i1, none⟩,
     ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 i2, none⟩] ++ evs_loop
  have hwalk : SailWalk e.canRead e.sail e.cpu fSail fCpu evs :=
    .step (by decide) hstep0 hs1_eq hag1
      (.step (by decide) hstep1 hs2_eq hag2
        (.step (by decide) hstep2 hs3_eq hag3 hwalk_loop))
  have hacc_all : evs.flatMap Event.accesses =
      [(⟨false, addr a.length, 8⟩ : DataAccess)] ++ loopAccesses a 0 (u64At m a.length) ++
        [(⟨true, addr a.out, 8⟩ : DataAccess)] := by
    dsimp only [evs]
    rw [List.flatMap_append, hacc_loop]
    have ha0_acc : dataAccessesAt e.cpu i0 = [⟨false, addr a.length, 8⟩] := by
      simp [dataAccessesAt, ha1]
    simp [dataAccessesAt, ha1]
  have hreads_eq : (project e fCpu evs).reads =
      ((([(⟨false, addr a.length, 8⟩ : DataAccess)] ++ loopAccesses a 0 (u64At m a.length))).flatMap
        DataAccess.addresses).filter
          (fun p => !(decide (stack e p)) && !(decide (image e p))) := by
    dsimp only [project, dataBytes]
    rw [hacc_all]
    have hfilt : ((([(⟨false, addr a.length, 8⟩ : DataAccess)] ++ loopAccesses a 0 (u64At m a.length) ++
        [(⟨true, addr a.out, 8⟩ : DataAccess)]).filter fun x => x.write == false)) =
        [⟨false, addr a.length, 8⟩] ++ loopAccesses a 0 (u64At m a.length) := by
      rw [List.filter_append, List.filter_append]
      have h1 : (([(⟨false, addr a.length, 8⟩ : DataAccess)].filter fun x => x.write == false)) =
          [⟨false, addr a.length, 8⟩] := rfl
      have h2 : ((loopAccesses a 0 (u64At m a.length)).filter fun x => x.write == false) =
          loopAccesses a 0 (u64At m a.length) := by
        rw [List.filter_eq_self]
        intro acc hacc
        rw [(loopAccesses_within a (u64At m a.length) hfitB (u64At m a.length) 0
          (Nat.zero_add _) acc hacc).1]
        rfl
      have h3 : (([(⟨true, addr a.out, 8⟩ : DataAccess)].filter fun x => x.write == false)) = [] := rfl
      rw [h1, h2, h3, List.append_nil]
    rw [hfilt]
  have hwrites_eq : (project e fCpu evs).writes =
      ((List.range 8).map fun j => addr a.out + BitVec.ofNat 64 j).filter
        (fun p => !(decide (stack e p)) && !(decide (image e p))) := by
    dsimp only [project, dataBytes]
    rw [hacc_all]
    have hfilt : ((([(⟨false, addr a.length, 8⟩ : DataAccess)] ++ loopAccesses a 0 (u64At m a.length) ++
        [(⟨true, addr a.out, 8⟩ : DataAccess)]).filter fun x => x.write == true)) =
        [⟨true, addr a.out, 8⟩] := by
      rw [List.filter_append, List.filter_append]
      have h1 : (([(⟨false, addr a.length, 8⟩ : DataAccess)].filter fun x => x.write == true)) = [] := rfl
      have h2 : ((loopAccesses a 0 (u64At m a.length)).filter fun x => x.write == true) = [] := by
        rw [List.filter_eq_nil_iff]
        intro acc hacc
        rw [(loopAccesses_within a (u64At m a.length) hfitB (u64At m a.length) 0
          (Nat.zero_add _) acc hacc).1]
        decide
      have h3 : (([(⟨true, addr a.out, 8⟩ : DataAccess)].filter fun x => x.write == true)) =
          [⟨true, addr a.out, 8⟩] := rfl
      rw [h1, h2, h3]; rfl
    rw [hfilt]
    simp [DataAccess.addresses]
  have hcalls_nil : (project e fCpu evs).calls = [] := by
    dsimp only [project, calls]
    rw [List.filterMap_eq_nil_iff]
    intro ev hev
    dsimp only [evs] at hev
    rw [List.mem_append] at hev
    rcases hev with hhead | htail
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hhead
      rcases hhead with rfl | rfl | rfl <;> rfl
    · rw [htg_loop ev htail]; rfl
  have hsteps_eq : (project e fCpu evs).steps = stepBound m a := by
    dsimp only [project, stepBound, evs]
    rw [List.length_append, hlen_loop]
    change 3 + (10 * u64At m a.length + 4) = 10 * u64At m a.length + 7
    omega
  have hcnt_lt64 : setBitCount m a.bits (u64At m a.length) < 2 ^ 64 := by
    have hle := setBitCount_le m a.bits (u64At m a.length)
    omega
  have hstatus : (fCpu.reg 10#5).toNat = Status.OK := by rw [ha0_f]; rfl
  have hpres_ne : ∀ r ∈ lp64dPreservedRegs,
      BitVec.ofNat 5 r ≠ 10#5 ∧ BitVec.ofNat 5 r ≠ 11#5 ∧ BitVec.ofNat 5 r ≠ 12#5 ∧
      BitVec.ofNat 5 r ≠ 13#5 ∧ BitVec.ofNat 5 r ≠ 14#5 ∧ BitVec.ofNat 5 r ≠ 15#5 ∧
      BitVec.ofNat 5 r ≠ 16#5 := by decide
  have hret : Returned e ⟨fSail, fCpu⟩ :=
    ⟨hpc_f, fun r hr =>
      let ⟨h10, h11, h12, h13, h14, h15, h16⟩ := hpres_ne r hr
      hkeep_f _ h10 h11 h12 h13 h14 h15 h16⟩
  have hsp_eq : ∀ ev ∈ evs, ev.sp = e.cpu.reg 2#5 := by
    intro ev hev
    dsimp only [evs] at hev
    rw [List.mem_append] at hev
    rcases hev with hhead | htail
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hhead
      rcases hhead with rfl | rfl | rfl
      · rfl
      · rw [hs1_eq, cpuStep_i0, reg_writeRegCpu_ne (by decide), cpuAdvance_reg]
      · rw [hs2_eq, cpuStep_i1, reg_writeRegCpu_ne (by decide), cpuAdvance_reg,
          hs1_eq, cpuStep_i0, reg_writeRegCpu_ne (by decide), cpuAdvance_reg]
    · exact hsp_loop ev htail
  have hstack0 : (project e fCpu evs).stack = 0 := by
    dsimp only [project]; exact stackUse_eq_zero_of_sp e evs hsp_eq
  refine ⟨fSail, fCpu, evs, hwalk, ?_, hret, hreads_eq, hwrites_eq, hcalls_nil, hsteps_eq⟩
  refine
    { result := ⟨hstatus, hcnt_lt64, by
        dsimp only [project]
        rw [hmem_f, u64At_store64Mem e.cpu.mem a.out _ hfitO, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hcnt_lt64]⟩
      writes := fun p hp => by
        rw [hwrites_eq, List.mem_filter] at hp
        simp only [List.mem_map, List.mem_range] at hp
        rcases hp.1 with ⟨j, hj, rfl⟩
        exact Or.inl (addr_within_sub hfitO (off := 0) (by decide) hj)
      reads := fun p hp => by
        rw [hreads_eq, List.mem_filter] at hp
        simp only [List.mem_flatMap, List.mem_append, List.mem_singleton] at hp
        rcases hp.1 with ⟨acc, rfl | hloop, hpa⟩
        · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hpa
          rcases hpa with ⟨j, hj, rfl⟩
          exact Or.inl (Or.inr (addr_within_sub hfitL (off := 0) (by decide) hj))
        · exact Or.inl (Or.inl ((loopAccesses_within a (u64At m a.length) hfitB
            (u64At m a.length) 0 (Nat.zero_add _) acc hloop).2 p hpa))
      unchanged := fun p hnw _ _ => by
        dsimp only [project]
        rw [hmem_f, store64Mem_outside e.cpu.mem a.out _ hfitO p hnw, hadm.memory p]
      rollback := fun _ _ hs => False.elim hs
      noFailedEffects := fun hne => by exfalso; exact hne hstatus
      calls := fun c hc => by rw [hcalls_nil] at hc; cases hc
      stack := by rw [hstack0]; exact Nat.zero_le _
      steps := by rw [hsteps_eq]
      effects := rfl }

theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a hent ⟨hfix, hadm⟩
  obtain ⟨fSail, fCpu, evs, hwalk, hguar, hret, _, _, _, _⟩ := eval_fn e m a hent hfix hadm
  refine ⟨⟨⟨fSail, fCpu⟩, project e fCpu evs, evs, ?_, rfl⟩, ?_⟩
  · rw [hfix.2.2.2.2.2.2.2]; exact hwalk
  · intro f' run' ⟨evs', hw', hproj⟩
    dsimp only [machine, Contract.machine] at f' hw' hproj ⊢
    rw [hfix.2.2.2.2.2.2.2] at hw'
    obtain ⟨rfl, hcpu, rfl⟩ := SailWalk.unique hwalk hw'
    rw [hproj]
    refine ⟨?_, ?_⟩
    · simpa [hcpu] using hguar
    · obtain ⟨fs', fc'⟩ := f'
      dsimp at hcpu
      subst hcpu
      exact hret

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2 ⟨hfix1, hadm1⟩ ⟨hfix2, hadm2⟩
    hpub hnonsec ⟨evs₁, hw₁, hproj₁⟩ ⟨evs₂, hw₂, hproj₂⟩
  dsimp only [machine, Contract.machine] at e₁ e₂ f₁ f₂ hfix1 hadm1 hfix2 hadm2 hpub hw₁ hproj₁ hw₂ hproj₂ ⊢
  obtain ⟨fSail₁, fCpu₁, evs₁', hwalk₁, _, _, hreads₁, hwrites₁, hcalls₁, hsteps₁⟩ :=
    eval_fn e₁ m₁ a hent1 hfix1 hadm1
  obtain ⟨fSail₂, fCpu₂, evs₂', hwalk₂, _, _, hreads₂, hwrites₂, hcalls₂, hsteps₂⟩ :=
    eval_fn e₂ m₂ a hent2 hfix2 hadm2
  rw [hfix1.2.2.2.2.2.2.2] at hw₁
  rw [hfix2.2.2.2.2.2.2.2] at hw₂
  obtain ⟨rfl, hcpu₁, rfl⟩ := SailWalk.unique hw₁ hwalk₁
  obtain ⟨rfl, hcpu₂, rfl⟩ := SailWalk.unique hw₂ hwalk₂
  have hn_eq : u64At m₁ a.length = u64At m₂ a.length := by
    apply u64At_eq_u64At_of_eq m₁ m₂ a.length
    intro j hj
    have hw : Within a.length 8 (addr (a.length + j)) := by
      have hfit := hent1.2.1
      have hto : (addr (a.length + j)).toNat = a.length + j := by
        unfold Fits at hfit
        simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.length + j < 2 ^ 64)]
      exact ⟨by rw [hto]; omega, by rw [hto]; omega⟩
    exact hnonsec (addr (a.length + j)) (Or.inr hw) (fun h => h)
  have hstk_eq : ∀ p, stack e₁ p ↔ stack e₂ p := by
    intro p
    dsimp only [stack]
    rw [hpub.2.2.2.2.2.2.1, hpub.2.2.2.1]
  have himg_eq : ∀ p, image e₁ p ↔ image e₂ p := by
    intro p
    dsimp only [image]
    rw [hpub.1, hpub.2.1]
  rw [hproj₁, hproj₂]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hcpu₁, hreads₁, hcpu₂, hreads₂, hn_eq]
    apply List.filter_congr
    intro p _
    congr 1
    · exact congrArg (fun b => !b) (decide_eq_decide.mpr (hstk_eq p))
    · exact congrArg (fun b => !b) (decide_eq_decide.mpr (himg_eq p))
  · rw [hcpu₁, hwrites₁, hcpu₂, hwrites₂]
    apply List.filter_congr
    intro p _
    congr 1
    · exact congrArg (fun b => !b) (decide_eq_decide.mpr (hstk_eq p))
    · exact congrArg (fun b => !b) (decide_eq_decide.mpr (himg_eq p))
  · rw [hcpu₁, hcalls₁, hcpu₂, hcalls₂]
  · rfl
  · rw [hcpu₁, hsteps₁, hcpu₂, hsteps₂, stepBound, stepBound, hn_eq]

private theorem readLE_zero_of (m : Lantern.Reference.Memory) (a : Nat) :
    ∀ n, (∀ j < n, m (addr (a + j)) = 0#8) → readLE m a n = 0
  | 0, _ => rfl
  | n + 1, h => by
    have h0 : (byteAt m a).toNat = 0 := by
      have hm0 := h 0 (Nat.zero_lt_succ n)
      simp only [Nat.add_zero] at hm0
      simp [byteAt, hm0]
    have hrest : readLE m (a + 1) n = 0 :=
      readLE_zero_of m (a + 1) n fun j hj => by
        rw [Nat.add_assoc]; exact h (1 + j) (by omega)
    simp [readLE, h0, hrest]

private def nvBase : Addr := 0x80000000#64
private def nvSp : Addr := 0x80040000#64
private def nvRa : Addr := 0x80001000#64
private def nvArgs : Args := ⟨0x80010000, 0x80020000, 0x80030000⟩

private def nvMem : Lantern.Reference.Memory := fun p =>
  if (p - nvBase).toNat < bytes0.size then linkedByte (p - nvBase).toNat else 0#8

private def nvRegs : Reg → Addr := fun r =>
  if r = 1#5 then nvRa
  else if r = 2#5 then nvSp
  else if r = 10#5 then addr nvArgs.bits
  else if r = 11#5 then addr nvArgs.length
  else if r = 12#5 then addr nvArgs.out
  else 0#64

private def nvCpu : CPU := { pc := nvBase, regs := nvRegs, mem := nvMem }

private def nvAddrs : List Nat :=
  ((List.range 44).map (0x80000000 + ·)) ++
  [0x80010000] ++
  ((List.range 8).map (0x80020000 + ·)) ++
  ((List.range 8).map (0x80030000 + ·))

private def nvMemMap : Std.ExtHashMap Nat (BitVec 8) :=
  Std.ExtHashMap.ofList (nvAddrs.map fun q => (q, nvMem (BitVec.ofNat 64 q)))

private def nvSail : SailMachine :=
  scalarStateInit nvCpu.pc nvCpu.reg nvMemMap

private def nvCanRead : Addr → Nat → Bool := fun a n =>
  decide (
    (0x80000000 ≤ a.toNat ∧ a.toNat + n ≤ 0x8000002c) ∨
    (0x80010000 ≤ a.toNat ∧ a.toNat + n ≤ 0x80010001) ∨
    (0x80020000 ≤ a.toNat ∧ a.toNat + n ≤ 0x80020008) ∨
    (0x80030000 ≤ a.toNat ∧ a.toNat + n ≤ 0x80030008))

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  have hboard : ScalarBoard nvSail := scalarStateInit_board nvCpu.pc nvCpu.reg nvMemMap
  have hregs : RegistersAgree nvSail nvCpu := scalarStateInit_regsAgree nvCpu nvMemMap
  have hnodup : nvAddrs.Pairwise (fun x y => (x == y) = false) := by decide
  have hram : RAMAgrees nvCanRead nvCpu.mem nvSail := by
    intro p hp
    have hp' : (0x80000000 ≤ p.toNat ∧ p.toNat ≤ 0x8000002b) ∨
        (0x80010000 ≤ p.toNat ∧ p.toNat ≤ 0x80010000) ∨
        (0x80020000 ≤ p.toNat ∧ p.toNat ≤ 0x80020007) ∨
        (0x80030000 ≤ p.toNat ∧ p.toNat ≤ 0x80030007) := by
      simpa [nvCanRead] using hp
    have hmem_in : p.toNat ∈ nvAddrs := by
      simp only [nvAddrs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_map, List.mem_range]
      rcases hp' with h | h | h | h
      · left; left; left; exact ⟨p.toNat - 0x80000000, by omega, by omega⟩
      · left; left; right; omega
      · left; right; exact ⟨p.toNat - 0x80020000, by omega, by omega⟩
      · right; exact ⟨p.toNat - 0x80030000, by omega, by omega⟩
    have hkv : (p.toNat, nvMem p) ∈ nvAddrs.map fun q => (q, nvMem (BitVec.ofNat 64 q)) :=
      List.mem_map.mpr ⟨p.toNat, hmem_in, by simp⟩
    have hpair : (nvAddrs.map fun q => (q, nvMem (BitVec.ofNat 64 q))).Pairwise
        (fun x y => (x.1 == y.1) = false) := by
      rw [List.pairwise_map]; exact hnodup
    have hmap : nvSail.mem.get? p.toNat =
        (Std.ExtHashMap.ofList (nvAddrs.map fun q => (q, nvMem (BitVec.ofNat 64 q))))[p.toNat]? := rfl
    rw [hmap]
    exact Std.ExtHashMap.getElem?_ofList_of_mem (beq_self_eq_true p.toNat) hpair hkv
  let e : Env :=
    { sail := nvSail
      cpu := nvCpu
      base := nvBase
      textBytes := bytes0.size
      entryOffset := 0
      bound := 0
      calleeName := fun _ => ""
      view := StateAgrees nvCanRead nvSail nvCpu
      board := Board nvBase nvSail
      placed := Loaded nvBase nvCpu
      imageRead := ∀ p, Within nvBase.toNat (bytes0.size + 2) p → nvCanRead p 1 = true
      canRead := nvCanRead
      canWrite := nvCanRead
      execRun := SailWalk nvCanRead }
  have hlen0 : u64At nvMem nvArgs.length = 0 := by
    apply readLE_zero_of nvMem nvArgs.length 8
    intro j hj
    have hnot : ¬((addr (nvArgs.length + j) - nvBase).toNat < bytes0.size) := by
      rw [bytes0_size]
      have hsub : (addr (nvArgs.length + j) - nvBase).toNat = 0x20000 + j := by
        simp only [addr, nvArgs, nvBase, BitVec.toNat_sub, BitVec.toNat_ofNat]
        omega
      rw [hsub]; omega
    simp only [nvMem, hnot, ite_false]
  have hplaced : Loaded nvBase nvCpu := by
    refine ⟨by decide, by decide, fun i hi => ?_⟩
    have hlt : i < 2 ^ 64 := by rw [bytes0_size] at hi; omega
    have hsub : ((nvBase + BitVec.ofNat 64 i) - nvBase).toNat = i := by
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    simp only [nvCpu, nvMem, hsub, hi, ite_true]
  refine ⟨e, nvMem, nvArgs,
    ⟨by decide, by unfold Fits nvArgs; decide, by rw [hlen0]; decide,
     by rw [hlen0]; unfold byteLen Fits nvArgs; decide,
     by decide, by unfold Fits nvArgs; decide,
     by rw [hlen0]; unfold Apart byteLen nvArgs; decide,
     by unfold Apart nvArgs; decide⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun a ha => by
      have ha' : (0x80000000 ≤ a.toNat ∧ a.toNat ≤ 0x8000002b) ∨
          (0x80010000 ≤ a.toNat ∧ a.toNat ≤ 0x80010000) ∨
          (0x80020000 ≤ a.toNat ∧ a.toNat ≤ 0x80020007) ∨
          (0x80030000 ≤ a.toNat ∧ a.toNat ≤ 0x80030007) := by
        simpa [e, nvCanRead] using ha
      rcases ha' with h | h | h | h <;> exact ⟨by omega, by omega⟩, rfl⟩,
    { board := hboard
      view := ⟨hregs, hram⟩
      placed := hplaced
      imageRead := fun p ⟨h1, h2⟩ => by
        rw [bytes0_size] at h2
        have hb0 : nvBase.toNat = 0x80000000 := rfl
        rw [hb0] at h1 h2
        exact decide_eq_true (Or.inl ⟨h1, by omega⟩)
      memory := fun _ => rfl
      pc := rfl
      argCount := by decide
      argRegs := fun i hi => by
        match i with
        | 0 => rfl
        | 1 => rfl
        | 2 => rfl
        | n + 3 => simp [argsList, GetSetBitCount.argsList] at hi
      argFit := fun x hx => by
        unfold argsList GetSetBitCount.argsList at hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> decide
      spAligned := by decide
      stackBound := rfl
      stackRAM := by decide
      raEven := by decide
      stackApart := fun p hp => by
        simp only [stack, e] at hp
        have hsp0 : (nvCpu.reg 2).toNat = 0x80040000 := rfl
        rw [hsp0] at hp; omega
      dataApart := fun p ⟨h1, h2⟩ => by
        simp only [image, Within, e] at *
        have hb0 : nvBase.toNat = 0x80000000 := rfl
        rw [hb0, bytes0_size]; dsimp [nvArgs] at h1 h2; omega
      stackPerm := fun p hp => by
        simp only [stack, e] at hp
        have hsp0 : (nvCpu.reg 2).toNat = 0x80040000 := rfl
        rw [hsp0] at hp; omega
      readPerm := fun p hp => by
        dsimp only [spec, GetSetBitCount.spec, readable] at hp
        rw [hlen0] at hp
        rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · dsimp only [nvArgs, byteLen] at h1 h2; exact decide_eq_true (Or.inr (Or.inl ⟨h1, by omega⟩))
        · dsimp only [nvArgs] at h1 h2; exact decide_eq_true (Or.inr (Or.inr (Or.inl ⟨h1, by omega⟩)))
      writePerm := fun p ⟨h1, h2⟩ => by
        dsimp only [nvArgs] at h1 h2
        exact ⟨decide_eq_true (Or.inr (Or.inr (Or.inr ⟨h1, by omega⟩))),
          decide_eq_true (Or.inr (Or.inr (Or.inr ⟨h1, by omega⟩)))⟩ }⟩

end Lantern.RISCV64.lantern_get_set_bit_count
end
