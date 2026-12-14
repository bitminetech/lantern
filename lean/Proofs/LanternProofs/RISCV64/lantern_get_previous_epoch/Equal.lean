import LanternReference.GetPreviousEpoch
import LanternModels.RISCV64
import LanternModels.RISCV64.lantern_get_previous_epochImage
import LanternProofs.RISCV64.Contract
import LanternProofs.RISCV64.Helpers
import LanternProofs.RISCV64.SailDataHelpers
import LanternProofs.RISCV64.lantern_get_current_epoch.Equal
import LanternProofs.RISCV64.lantern_saturating_sub.Equal
import LanternProofs.RISCV64.lantern_compute_epoch_at_slot.Equal

/-!
RISC-V (`RV64GC`, LP64D) formal equivalence proof for `lantern_get_previous_epoch`.
Composes the verified `lantern_get_current_epoch` and `lantern_saturating_sub`
proofs at both call sites across `mainnet` and `minimal` presets.
-/
noncomputable section
set_option maxRecDepth 262144

namespace Lantern.RISCV64.lantern_get_previous_epoch

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models
open Lantern.Models.RISCV64
open Lantern.Models.RISCV64.lantern_get_previous_epoch
open Lantern.Reference
open Lantern.Reference.GetPreviousEpoch
open Lantern.Contract
open Lantern.Proofs.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem


abbrev spec := Lantern.Reference.GetPreviousEpoch.spec

def argsList (a : Args) : List Nat := [a.state, a.out]

def stepBound : Lantern.Reference.Memory → Args → Nat := fun _ _ => 37

/-! ## Linked Bytes & Instruction Table -/

def auipcWord (hi20 : BitVec 20) : BitVec 32 :=
  (hi20.setWidth 32 <<< 12) ||| (0x00000097#32 : BitVec 32)

def jalrWord (lo12 : BitVec 12) : BitVec 32 :=
  (lo12.signExtend 32 <<< 20) ||| (0x000080e7#32 : BitVec 32)

def linkedByte (hi1 : BitVec 20) (lo1 : BitVec 12) (hi2 : BitVec 20) (lo2 : BitVec 12) (i : Nat) :
    BitVec 8 :=
  let w8 := auipcWord hi1
  let w12 := jalrWord lo1
  let w26 := auipcWord hi2
  let w30 := jalrWord lo2
  if i = 8 then w8.extractLsb' 0 8
  else if i = 9 then w8.extractLsb' 8 8
  else if i = 10 then w8.extractLsb' 16 8
  else if i = 11 then w8.extractLsb' 24 8
  else if i = 12 then w12.extractLsb' 0 8
  else if i = 13 then w12.extractLsb' 8 8
  else if i = 14 then w12.extractLsb' 16 8
  else if i = 15 then w12.extractLsb' 24 8
  else if i = 26 then w26.extractLsb' 0 8
  else if i = 27 then w26.extractLsb' 8 8
  else if i = 28 then w26.extractLsb' 16 8
  else if i = 29 then w26.extractLsb' 24 8
  else if i = 30 then w30.extractLsb' 0 8
  else if i = 31 then w30.extractLsb' 8 8
  else if i = 32 then w30.extractLsb' 16 8
  else if i = 33 then w30.extractLsb' 24 8
  else bytes0[i]!.toBitVec

private abbrev pInst0 : instruction := .Make_instruction_C (.C_ADDI16SP 61#6)
private abbrev pInst1 : instruction := .Make_instruction_C (.C_SDSP (4#6, .Regidx 1#5))
private abbrev pInst2 : instruction := .Make_instruction_C (.C_SDSP (0#6, .Regidx 11#5))
private abbrev pInst3 : instruction := .Make_instruction_C (.C_ADDI4SPN (.Cregidx 3#3, 2#8))
private abbrev pInst4 (hi1 : BitVec 20) : instruction := .Make_instruction_U (.UTYPE (hi1, .Regidx 1#5, .AUIPC))
private abbrev pInst5 (lo1 : BitVec 12) : instruction := .Make_instruction_J (.JALR (lo1, .Regidx 1#5, .Regidx 1#5))
private abbrev pInst6 : instruction := .Make_instruction_C (.C_LI (1#6, .Regidx 5#5))
private abbrev pInst7 : instruction := .Make_instruction_C (.C_SDSP (2#6, .Regidx 5#5))
private abbrev pInst8 : instruction := .Make_instruction_C (.C_ADDI4SPN (.Cregidx 2#3, 2#8))
private abbrev pInst9 : instruction := .Make_instruction_C (.C_ADDI4SPN (.Cregidx 3#3, 4#8))
private abbrev pInst10 : instruction := .Make_instruction_C (.C_LDSP (0#6, .Regidx 12#5))
private abbrev pInst11 (hi2 : BitVec 20) : instruction := .Make_instruction_U (.UTYPE (hi2, .Regidx 1#5, .AUIPC))
private abbrev pInst12 (lo2 : BitVec 12) : instruction := .Make_instruction_J (.JALR (lo2, .Regidx 1#5, .Regidx 1#5))
private abbrev pInst13 : instruction := .Make_instruction_C (.C_LDSP (4#6, .Regidx 1#5))
private abbrev pInst14 : instruction := .Make_instruction_C (.C_ADDI16SP 3#6)
private abbrev pInst15 : instruction := .Make_instruction_C (.C_JR (.Regidx 1#5))

private abbrev c1Inst0 : instruction := .Make_instruction_C (.C_ADDI (0x30#6, .Regidx 2#5))
private abbrev c1Inst1 : instruction := .Make_instruction_C (.C_SDSP (0#6, .Regidx 1#5))
private abbrev c1Inst2 : instruction := .Make_instruction_I (.ITYPE (0x030#12, .Regidx 10#5, .Regidx 10#5, .ADDI))
private abbrev c1Inst5 : instruction := .Make_instruction_C (.C_LDSP (0#6, .Regidx 1#5))
private abbrev c1Inst6 : instruction := .Make_instruction_C (.C_ADDI (0x10#6, .Regidx 2#5))

private abbrev c3Inst0 : instruction := .Make_instruction_C (.C_LD (0#5, ⟨2#3⟩, ⟨4#3⟩))
private abbrev c3Inst1 (p : Preset) : instruction :=
  .Make_instruction_C (.C_SRLI (if p = .mainnet then 5#6 else 3#6, ⟨4#3⟩))
private abbrev c3Inst2 : instruction := .Make_instruction_C (.C_SD (0#5, ⟨3#3⟩, ⟨4#3⟩))
private abbrev c3Inst3 : instruction := .Make_instruction_C (.C_LI (0#6, .Regidx 10#5))

private abbrev c2Inst0 : instruction := _root_.Lantern.RISCV64.lantern_saturating_sub.i0
private abbrev c2Inst1 : instruction := _root_.Lantern.RISCV64.lantern_saturating_sub.i1
private abbrev c2Inst2 : instruction := _root_.Lantern.RISCV64.lantern_saturating_sub.i2
private abbrev c2Inst3 : instruction := _root_.Lantern.RISCV64.lantern_saturating_sub.i3
private abbrev c2Inst4 : instruction := _root_.Lantern.RISCV64.lantern_saturating_sub.i4
private abbrev c2Inst5 : instruction := _root_.Lantern.RISCV64.lantern_saturating_sub.i5
private abbrev c2Inst6 : instruction := _root_.Lantern.RISCV64.lantern_saturating_sub.i6

/-! ## CPU Transition & DWalk Semantics -/

def dataAccessesAt (s : CPU) : instruction → List DataAccess
  | .Make_instruction_C (.C_SDSP (4#6, .Regidx 1#5)) => [⟨true, s.reg 2#5 + 32#64, 8⟩]
  | .Make_instruction_C (.C_SDSP (0#6, .Regidx 11#5)) => [⟨true, s.reg 2#5, 8⟩]
  | .Make_instruction_C (.C_SDSP (2#6, .Regidx 5#5)) => [⟨true, s.reg 2#5 + 16#64, 8⟩]
  | .Make_instruction_C (.C_LDSP (0#6, .Regidx 12#5)) => [⟨false, s.reg 2#5, 8⟩]
  | .Make_instruction_C (.C_LDSP (4#6, .Regidx 1#5)) => [⟨false, s.reg 2#5 + 32#64, 8⟩]
  | .Make_instruction_C (.C_LD (0#5, .Cregidx 2#3, .Cregidx 5#3)) => [⟨false, s.reg 10#5, 8⟩]
  | .Make_instruction_C (.C_LD (0#5, .Cregidx 3#3, .Cregidx 6#3)) => [⟨false, s.reg 11#5, 8⟩]
  | .Make_instruction_C (.C_SD (0#5, .Cregidx 4#3, .Cregidx 7#3)) => [⟨true, s.reg 12#5, 8⟩]
  | i => _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.dataAccessesAt s i

def targetAt (s : CPU) : instruction → Option Addr := _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.targetAt s

def mkEvent (s : CPU) (i : instruction) : Event :=
  ⟨s.pc, s.reg 2#5, dataAccessesAt s i, targetAt s i⟩

def memWrite64 (m : Lantern.Reference.Memory) (a v : Addr) : Lantern.Reference.Memory :=
  fun p =>
    if p = a + 7#64 then v.extractLsb' 56 8
    else if p = a + 6#64 then v.extractLsb' 48 8
    else if p = a + 5#64 then v.extractLsb' 40 8
    else if p = a + 4#64 then v.extractLsb' 32 8
    else if p = a + 3#64 then v.extractLsb' 24 8
    else if p = a + 2#64 then v.extractLsb' 16 8
    else if p = a + 1#64 then v.extractLsb' 8 8
    else if p = a then v.extractLsb' 0 8
    else m p

private theorem memWrite64_outside (m : Lantern.Reference.Memory) (base v : Addr)
    (hfit : base.toNat + 8 ≤ 2 ^ 64) (q : Address) (hnot : ¬Within base.toNat 8 q) :
    memWrite64 m base v q = m q := by
  have heq : ∀ j < 8, q ≠ base + BitVec.ofNat 64 j := by
    intro j hj heqp
    apply hnot; unfold Within
    have h1 : (base + BitVec.ofNat 64 j).toNat = base.toNat + j := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : base.toNat + j < 2 ^ 64)]
    rw [heqp, h1]; omega
  have h0 := heq 0 (by omega); have h1 := heq 1 (by omega)
  have h2 := heq 2 (by omega); have h3 := heq 3 (by omega)
  have h4 := heq 4 (by omega); have h5 := heq 5 (by omega)
  have h6 := heq 6 (by omega); have h7 := heq 7 (by omega)
  simp only [BitVec.add_zero] at h0
  simp [memWrite64, h0, h1, h2, h3, h4, h5, h6, h7]

private theorem memWrite64_byte (m : Lantern.Reference.Memory) (base v : Addr)
    (hfit : base.toNat + 8 ≤ 2 ^ 64) (j : Nat) (hj : j < 8) :
    memWrite64 m base v (base + BitVec.ofNat 64 j) = v.extractLsb' (8 * j) 8 := by
  have hnat : ∀ k < 8, (base + BitVec.ofNat 64 k).toNat = base.toNat + k := by
    intro k hk
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + k < 2 ^ 64)]
  have hne : ∀ k < 8, k ≠ j → base + BitVec.ofNat 64 j ≠ base + BitVec.ofNat 64 k := fun k hk hne heq => by
    have h1 := congrArg BitVec.toNat heq
    rw [hnat j hj, hnat k hk] at h1; omega
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp [memWrite64] <;> omega

private theorem u64At_memWrite64 (m : Lantern.Reference.Memory) (base v : Addr)
    (hfit : Fits base.toNat 8) :
    u64At (memWrite64 m base v) base.toNat = v.toNat := by
  have hfit' : base.toNat + 8 ≤ 2 ^ 64 := hfit
  have hb (j : Nat) (hj : j < 8) :
      (byteAt (memWrite64 m base v) (base.toNat + j)).toNat = (v.toNat / 256 ^ j) % 256 := by
    unfold byteAt addr
    have heq : BitVec.ofNat 64 (base.toNat + j) = base + BitVec.ofNat 64 j := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [heq, memWrite64_byte m base v hfit' j hj]
    change (v.extractLsb' (8 * j) 8).toNat = (v.toNat / 256 ^ j) % 256
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
      show (2 ^ (8 * j) : Nat) = 256 ^ j by rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul]]
  have b0 := hb 0 (by omega); have b1 := hb 1 (by omega)
  have b2 := hb 2 (by omega); have b3 := hb 3 (by omega)
  have b4 := hb 4 (by omega); have b5 := hb 5 (by omega)
  have b6 := hb 6 (by omega); have b7 := hb 7 (by omega)
  simp only [Nat.add_zero] at b0
  simp only [u64At, readLE, Nat.add_assoc, b0, b1, b2, b3, b4, b5, b6, b7]
  have hv : v.toNat < 2 ^ 64 := v.isLt; omega

private theorem read64Mem_memWrite64_self (m : Lantern.Reference.Memory) (base v : Addr)
    (hfit : Fits base.toNat 8) :
    read64Mem (memWrite64 m base v) base = v := by
  have hu := u64At_memWrite64 m base v hfit
  have h1 := read64Mem_eq_u64At (memWrite64 m base v) base.toNat hfit
  rw [show addr base.toNat = base from by apply BitVec.eq_of_toNat_eq; simp [addr]] at h1
  apply BitVec.eq_of_toNat_eq; omega

def cpuStep (s : CPU) : instruction → CPU
  | .Make_instruction_C (.C_ADDI16SP 61#6) =>
      cpuPut (cpuAdvance s 2) 2#5 (s.reg 2#5 + (0xfd0#12 : BitVec 12).signExtend 64)
  | .Make_instruction_C (.C_SDSP (4#6, .Regidx 1#5)) =>
      { cpuAdvance s 2 with mem := memWrite64 s.mem (s.reg 2#5 + 32#64) (s.reg 1#5) }
  | .Make_instruction_C (.C_SDSP (0#6, .Regidx 11#5)) =>
      { cpuAdvance s 2 with mem := memWrite64 s.mem (s.reg 2#5) (s.reg 11#5) }
  | .Make_instruction_C (.C_ADDI4SPN (.Cregidx 3#3, 2#8)) =>
      cpuPut (cpuAdvance s 2) 11#5 (s.reg 2#5 + 8#64)
  | .Make_instruction_C (.C_LI (1#6, .Regidx 5#5)) =>
      cpuPut (cpuAdvance s 2) 5#5 1#64
  | .Make_instruction_C (.C_SDSP (2#6, .Regidx 5#5)) =>
      { cpuAdvance s 2 with mem := memWrite64 s.mem (s.reg 2#5 + 16#64) (s.reg 5#5) }
  | .Make_instruction_C (.C_ADDI4SPN (.Cregidx 2#3, 2#8)) =>
      cpuPut (cpuAdvance s 2) 10#5 (s.reg 2#5 + 8#64)
  | .Make_instruction_C (.C_ADDI4SPN (.Cregidx 3#3, 4#8)) =>
      cpuPut (cpuAdvance s 2) 11#5 (s.reg 2#5 + 16#64)
  | .Make_instruction_C (.C_LDSP (0#6, .Regidx 12#5)) =>
      cpuPut (cpuAdvance s 2) 12#5 (read64Mem s.mem (s.reg 2#5))
  | .Make_instruction_C (.C_LDSP (4#6, .Regidx 1#5)) =>
      cpuPut (cpuAdvance s 2) 1#5 (read64Mem s.mem (s.reg 2#5 + 32#64))
  | .Make_instruction_C (.C_ADDI16SP 3#6) =>
      cpuPut (cpuAdvance s 2) 2#5 (s.reg 2#5 + (0x030#12 : BitVec 12).signExtend 64)
  | .Make_instruction_C (.C_LD (0#5, .Cregidx 2#3, .Cregidx 5#3)) =>
      cpuPut (cpuAdvance s 2) 13#5 (read64Mem s.mem (s.reg 10#5))
  | .Make_instruction_C (.C_LD (0#5, .Cregidx 3#3, .Cregidx 6#3)) =>
      cpuPut (cpuAdvance s 2) 14#5 (read64Mem s.mem (s.reg 11#5))
  | .Make_instruction_C (.C_LI (0#6, .Regidx 15#5)) =>
      cpuPut (cpuAdvance s 2) 15#5 0#64
  | .Make_instruction_B (.BTYPE (8#13, .Regidx 13#5, .Regidx 14#5, .BGEU)) =>
      if !(s.reg 14#5 < s.reg 13#5) then { s with pc := s.pc + 8#64 } else cpuAdvance s 4
  | .Make_instruction_R (.RTYPE (.Regidx 14#5, .Regidx 13#5, .Regidx 15#5, .SUB)) =>
      cpuPut (cpuAdvance s 4) 15#5 (s.reg 13#5 - s.reg 14#5)
  | .Make_instruction_C (.C_SD (0#5, .Cregidx 4#3, .Cregidx 7#3)) =>
      { cpuAdvance s 2 with mem := memWrite64 s.mem (s.reg 12#5) (s.reg 15#5) }
  | .Make_instruction_C (.C_LI (0#6, .Regidx 10#5)) =>
      cpuPut (cpuAdvance s 2) 10#5 0#64
  | i => _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.cpuStep s i
def isCall : instruction → Bool := _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.isCall
def isRet : instruction → Bool := _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.isRet

private theorem c1_store64Mem_eq_memWrite64 :
    _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.store64Mem = memWrite64 := rfl

private theorem cpuStep_c1_1 (s : CPU) : cpuStep s c1Inst1 =
    { cpuAdvance s 2 with mem := memWrite64 s.mem (s.reg 2#5) (s.reg 1#5) } := rfl

private theorem cpuStep_c1_2 (s : CPU) : cpuStep s c1Inst2 =
    cpuPut (cpuAdvance s 4) 10#5 (s.reg 10#5 + (0x030#12 : BitVec 12).signExtend 64) := rfl

private theorem cpuStep_p4 (s : CPU) (hi : BitVec 20) : cpuStep s (pInst4 hi) =
    cpuPut (cpuAdvance s 4) 1#5 (s.pc + (hi +++ 0#12).signExtend 64) := rfl

private theorem cpuStep_p5 (s : CPU) (lo : BitVec 12) : cpuStep s (pInst5 lo) =
    { cpuPut s 1#5 (cpuAdvance s 4).pc with pc := Sail.BitVec.update (s.reg 1#5 + lo.signExtend 64) 0 0#1 } := rfl

private theorem cpuStep_c3_0 (s : CPU) : cpuStep s c3Inst0 =
    _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.stepCPU c3Inst0 s := rfl

private theorem cpuStep_c3_1 (s : CPU) (p : Preset) : cpuStep s (c3Inst1 p) =
    _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.stepCPU (c3Inst1 p) s := by cases p <;> rfl

private theorem cpuStep_c3_2 (s : CPU) : cpuStep s c3Inst2 =
    _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.stepCPU c3Inst2 s := rfl

private theorem cpuStep_c3_3 (s : CPU) : cpuStep s c3Inst3 =
    _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.stepCPU c3Inst3 s := rfl

private theorem cpuStep_p15 (s : CPU) : cpuStep s pInst15 =
    { s with pc := s.reg 1#5 } := rfl

private theorem cpuStep_c1_5 (s : CPU) : cpuStep s c1Inst5 =
    cpuPut (cpuAdvance s 2) 1#5 (read64Mem s.mem (s.reg 2#5)) := rfl

private theorem cpuStep_c1_6 (s : CPU) : cpuStep s c1Inst6 =
    cpuPut (cpuAdvance s 2) 2#5 (s.reg 2#5 + (0x10#6 : BitVec 6).signExtend 64) := rfl

private theorem cpuStep_p0 (s : CPU) : cpuStep s pInst0 =
    cpuPut (cpuAdvance s 2) 2#5 (s.reg 2#5 + (0xfd0#12 : BitVec 12).signExtend 64) := rfl

private theorem cpuStep_p1 (s : CPU) : cpuStep s pInst1 =
    { cpuAdvance s 2 with mem := memWrite64 s.mem (s.reg 2#5 + 32#64) (s.reg 1#5) } := rfl

private theorem cpuStep_p2 (s : CPU) : cpuStep s pInst2 =
    { cpuAdvance s 2 with mem := memWrite64 s.mem (s.reg 2#5) (s.reg 11#5) } := rfl

private theorem cpuStep_p3 (s : CPU) : cpuStep s pInst3 =
    cpuPut (cpuAdvance s 2) 11#5 (s.reg 2#5 + 8#64) := rfl

private theorem cpuStep_p6 (s : CPU) : cpuStep s pInst6 =
    cpuPut (cpuAdvance s 2) 5#5 1#64 := rfl

private theorem cpuStep_p7 (s : CPU) : cpuStep s pInst7 =
    { cpuAdvance s 2 with mem := memWrite64 s.mem (s.reg 2#5 + 16#64) (s.reg 5#5) } := rfl

private theorem cpuStep_p8 (s : CPU) : cpuStep s pInst8 =
    cpuPut (cpuAdvance s 2) 10#5 (s.reg 2#5 + 8#64) := rfl

private theorem cpuStep_p9 (s : CPU) : cpuStep s pInst9 =
    cpuPut (cpuAdvance s 2) 11#5 (s.reg 2#5 + 16#64) := rfl

private theorem cpuStep_p10 (s : CPU) : cpuStep s pInst10 =
    cpuPut (cpuAdvance s 2) 12#5 (read64Mem s.mem (s.reg 2#5)) := rfl

private theorem cpuStep_p13 (s : CPU) : cpuStep s pInst13 =
    cpuPut (cpuAdvance s 2) 1#5 (read64Mem s.mem (s.reg 2#5 + 32#64)) := rfl

private theorem cpuStep_p14 (s : CPU) : cpuStep s pInst14 =
    cpuPut (cpuAdvance s 2) 2#5 (s.reg 2#5 + (0x030#12 : BitVec 12).signExtend 64) := rfl

private theorem cpuPut_eq_writeRegCpu :
    cpuPut = writeRegCpu := rfl

private theorem c3_cpuPut_eq_writeRegCpu :
    _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.cpuPut = writeRegCpu := rfl

private theorem with_regs_reg (p : Addr) (s : CPU) (m : Lantern.Reference.Memory) (r : Reg) :
    ({ pc := p, regs := s.regs, mem := m } : CPU).reg r = s.reg r := rfl

inductive SailDWalk (canRead : Addr → Nat → Bool) :
    Nat → SailMachine → CPU → SailMachine → CPU → List Event → Prop
  | done {m m' : SailMachine} {s s' : CPU} {i : instruction} :
      isRet i = true →
      stepScalar.run m = .ok (some i) m' →
      s' = cpuStep s i →
      StateAgrees canRead m' s' →
      SailDWalk canRead 0 m s m' s' [mkEvent s i]
  | ret {d : Nat} {m m1 m' : SailMachine} {s s1 s' : CPU} {i : instruction} {evs : List Event} :
      isRet i = true →
      stepScalar.run m = .ok (some i) m1 →
      s1 = cpuStep s i →
      StateAgrees canRead m1 s1 →
      SailDWalk canRead d m1 s1 m' s' evs →
      SailDWalk canRead (d + 1) m s m' s' (mkEvent s i :: evs)
  | call {d : Nat} {m m1 m' : SailMachine} {s s1 s' : CPU} {i : instruction} {evs : List Event} :
      isCall i = true →
      stepScalar.run m = .ok (some i) m1 →
      s1 = cpuStep s i →
      StateAgrees canRead m1 s1 →
      SailDWalk canRead (d + 1) m1 s1 m' s' evs →
      SailDWalk canRead d m s m' s' (mkEvent s i :: evs)
  | step {d : Nat} {m m1 m' : SailMachine} {s s1 s' : CPU} {i : instruction} {evs : List Event} :
      isCall i = false →
      isRet i = false →
      stepScalar.run m = .ok (some i) m1 →
      s1 = cpuStep s i →
      StateAgrees canRead m1 s1 →
      SailDWalk canRead d m1 s1 m' s' evs →
      SailDWalk canRead d m s m' s' (mkEvent s i :: evs)

private theorem isCall_not_isRet {i : instruction} (hc : isCall i = true) : isRet i = false := by
  cases i with
  | Make_instruction_C c =>
    simp [isCall, _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.isCall] at hc
  | Make_instruction_J j =>
    simp [isRet, _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.isRet]
  | _ =>
    simp [isRet, _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.isRet]

private theorem SailDWalk.unique {canRead : Addr → Nat → Bool} {d : Nat}
    {m m₁' m₂' : SailMachine} {s s₁' s₂' : CPU} {evs₁ evs₂ : List Event}
    (w₁ : SailDWalk canRead d m s m₁' s₁' evs₁)
    (w₂ : SailDWalk canRead d m s m₂' s₂' evs₂) :
    m₁' = m₂' ∧ s₁' = s₂' ∧ evs₁ = evs₂ := by
  induction w₁ generalizing m₂' s₂' evs₂ with
  | done hRet₁ hRun₁ hCpu₁ _ =>
    cases w₂ with
    | done _ hRun₂ hCpu₂ _ =>
      rw [hRun₁] at hRun₂
      obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      exact ⟨(EStateM.Result.ok.inj hRun₂).2, hCpu₁.trans hCpu₂.symm, rfl⟩
    | call hCall₂ hRun₂ _ _ _ =>
      rw [hRun₁] at hRun₂; obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      rw [isCall_not_isRet hCall₂] at hRet₁; cases hRet₁
    | step _ hNotRet₂ hRun₂ _ _ _ =>
      rw [hRun₁] at hRun₂; obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      rw [hRet₁] at hNotRet₂; cases hNotRet₂
  | ret hRet₁ hRun₁ hCpu₁ _ rest₁ ih =>
    cases w₂ with
    | ret _ hRun₂ hCpu₂ _ rest₂ =>
      rw [hRun₁] at hRun₂
      obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      obtain rfl := (EStateM.Result.ok.inj hRun₂).2
      subst hCpu₁; subst hCpu₂
      obtain ⟨hm, hs, hevs⟩ := ih rest₂
      exact ⟨hm, hs, congrArg (_ :: ·) hevs⟩
    | call hCall₂ hRun₂ _ _ _ =>
      rw [hRun₁] at hRun₂; obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      rw [isCall_not_isRet hCall₂] at hRet₁; cases hRet₁
    | step _ hNotRet₂ hRun₂ _ _ _ =>
      rw [hRun₁] at hRun₂; obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      rw [hRet₁] at hNotRet₂; cases hNotRet₂
  | call hCall₁ hRun₁ hCpu₁ _ rest₁ ih =>
    cases w₂ with
    | done hRet₂ hRun₂ _ _ =>
      rw [hRun₁] at hRun₂; obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      rw [isCall_not_isRet hCall₁] at hRet₂; cases hRet₂
    | ret hRet₂ hRun₂ _ _ _ =>
      rw [hRun₁] at hRun₂; obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      rw [isCall_not_isRet hCall₁] at hRet₂; cases hRet₂
    | call _ hRun₂ hCpu₂ _ rest₂ =>
      rw [hRun₁] at hRun₂
      obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      obtain rfl := (EStateM.Result.ok.inj hRun₂).2
      subst hCpu₁; subst hCpu₂
      obtain ⟨hm, hs, hevs⟩ := ih rest₂
      exact ⟨hm, hs, congrArg (_ :: ·) hevs⟩
    | step hNot₁ _ hRun₂ _ _ _ =>
      rw [hRun₁] at hRun₂; obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      rw [hCall₁] at hNot₁; cases hNot₁
  | step hNot₁ hNotRet₁ hRun₁ hCpu₁ _ rest₁ ih =>
    cases w₂ with
    | done hRet₂ hRun₂ _ _ =>
      rw [hRun₁] at hRun₂; obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      rw [hNotRet₁] at hRet₂; cases hRet₂
    | ret hRet₂ hRun₂ _ _ _ =>
      rw [hRun₁] at hRun₂; obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      rw [hNotRet₁] at hRet₂; cases hRet₂
    | call hCall₂ hRun₂ _ _ _ =>
      rw [hRun₁] at hRun₂; obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      rw [hNot₁] at hCall₂; cases hCall₂
    | step _ _ hRun₂ hCpu₂ _ rest₂ =>
      rw [hRun₁] at hRun₂
      obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      obtain rfl := (EStateM.Result.ok.inj hRun₂).2
      subst hCpu₁; subst hCpu₂
      obtain ⟨hm, hs, hevs⟩ := ih rest₂
      exact ⟨hm, hs, congrArg (_ :: ·) hevs⟩

/-! ## Environment Contract (`HasCalleePreset`, `fixEnv`, `machine`) -/

def HasCalleePreset (e : Env) (p : Preset) : Prop :=
  e.textBytes = bytes0.size ∧
  e.entryOffset = 0 ∧
  e.board = ScalarBoard e.sail ∧
  e.view = StateAgrees e.canRead e.sail e.cpu ∧
  e.imageRead = (∀ q, image e q → e.canRead q 1 = true) ∧
  (∀ a, e.canRead a 1 = true → RAMWindow a 1) ∧
  e.execRun = SailDWalk e.canRead 0 ∧
  ∃ c1Base c2Base c3Base : Addr,
  ∃ hi1 hi2 hi3 : BitVec 20, ∃ lo1 lo2 lo3 : BitVec 12,
    relocations0 = [⟨0x8, "lantern_get_current_epoch", "R_RISCV_CALL_PLT"⟩,
                    ⟨0x1a, "lantern_saturating_sub", "R_RISCV_CALL_PLT"⟩] ∧
    e.calleeName c1Base = "lantern_get_current_epoch" ∧
    e.calleeName c2Base = "lantern_saturating_sub" ∧
    e.calleeName c3Base = "lantern_compute_epoch_at_slot" ∧
    (e.base + 8#64 + (hi1.signExtend 64 <<< 12)) + lo1.signExtend 64 = c1Base ∧
    (e.base + 26#64 + (hi2.signExtend 64 <<< 12)) + lo2.signExtend 64 = c2Base ∧
    (c1Base + 8#64 + (hi3.signExtend 64 <<< 12)) + lo3.signExtend 64 = c3Base ∧
    e.placed = (RAMWindow e.base 40 ∧ e.base.toNat % 4 = 0 ∧
      ∀ i < bytes0.size, e.cpu.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i) ∧
    RAMWindow c1Base 24 ∧ c1Base.toNat % 4 = 0 ∧
    (∀ j < 24, e.canRead (c1Base + BitVec.ofNat 64 j) 1 = true) ∧
    (∀ q, Within c1Base.toNat 24 q →
      e.canRead q 1 = true ∧ ¬stack e q ∧ ¬image e q ∧ ¬e.canWrite q 1 = true) ∧
    (∀ i < _root_.Lantern.Models.RISCV64.lantern_get_current_epoch.bytes0.size,
      e.cpu.mem (c1Base + BitVec.ofNat 64 i) = _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.linkedByte hi3 lo3 i) ∧
    RAMWindow c3Base 12 ∧ c3Base.toNat % 4 = 0 ∧
    (∀ j < 12, e.canRead (c3Base + BitVec.ofNat 64 j) 1 = true) ∧
    (∀ q, Within c3Base.toNat 10 q →
      e.canRead q 1 = true ∧ ¬stack e q ∧ ¬image e q ∧ ¬Within c1Base.toNat 24 q ∧ ¬e.canWrite q 1 = true) ∧
    (∀ i < (_root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.presetBytes p).size,
      e.cpu.mem (c3Base + BitVec.ofNat 64 i) = (_root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.presetBytes p)[i]!.toBitVec) ∧
    RAMWindow c2Base 20 ∧ c2Base.toNat % 4 = 0 ∧
    (∀ j < 20, e.canRead (c2Base + BitVec.ofNat 64 j) 1 = true) ∧
    (∀ q, Within c2Base.toNat 20 q →
      e.canRead q 1 = true ∧ ¬stack e q ∧ ¬image e q ∧ ¬e.canWrite q 1 = true) ∧
    (∀ i < 20,
      e.cpu.mem (c2Base + BitVec.ofNat 64 i) = _root_.Lantern.RISCV64.lantern_saturating_sub.linkedByte i)

def fixEnv (e : Env) : Prop :=
  ∃ p : Preset, HasCalleePreset e p

def machine : Lantern.Contract.Machine Args :=
  let base := Lantern.Proofs.RISCV64.Contract.machine spec argsList fixEnv
  { base with admissible := fun e m a => base.admissible e m a ∧ HasCalleePreset e a.preset }

/-! ## Word Arithmetic, Fetch & Decode Helpers -/

private theorem or_add_of_lt {a b k : Nat} (hb : b < 2 ^ k) :
    (a * 2 ^ k) ||| b = a * 2 ^ k + b := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or]
  have hmul : a * 2 ^ k = a <<< k := (Nat.shiftLeft_eq a k).symm
  rw [hmul, Nat.shiftLeft_add_eq_or_of_lt hb, Nat.testBit_or]

private theorem getLsbD_bvAppend {n m : Nat} (x : BitVec n) (y : BitVec m) (k : Nat) :
    (x.append y).getLsbD k = if k < m then y.getLsbD k else x.getLsbD (k - m) :=
  BitVec.getLsbD_append

private theorem word32_of_bytes (w : BitVec 32) :
    (((w.extractLsb' 24 8).append (w.extractLsb' 16 8)).append
      (w.extractLsb' 8 8)).append (w.extractLsb' 0 8) = w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [getLsbD_bvAppend, BitVec.getLsbD_extractLsb']
  have hcases : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) := by omega
  rcases hcases with hc | hc | hc | hc
  · simp [show i < 8 by omega]
  · simp [show ¬(i < 8) by omega, show i - 8 < 8 by omega,
      show 8 + (i - 8) = i by omega]
  · simp [show ¬(i < 8) by omega, show ¬(i - 8 < 8) by omega, show i - 8 - 8 < 8 by omega,
      show 16 + (i - 8 - 8) = i by omega]
  · simp [show ¬(i < 8) by omega, show ¬(i - 8 < 8) by omega, show ¬(i - 8 - 8 < 8) by omega,
      show i - 8 - 8 - 8 < 8 by omega, show 24 + (i - 8 - 8 - 8) = i by omega]

private theorem isRVC_word32_of_op {w : BitVec 32} (hop : Sail.BitVec.extractLsb w 1 0 = 3#2) :
    isRVC (Sail.BitVec.extractLsb w 15 0) = false := by
  have h01 : (w.extractLsb' 0 16).extractLsb' 0 2 = w.extractLsb' 0 2 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BitVec.getLsbD_extractLsb']
  change (w.extractLsb' 0 2) = 3#2 at hop
  change isRVC (w.extractLsb' 0 16) = false
  have heq : (w.extractLsb' 0 16).extractLsb' 0 2 = 3#2 := h01.trans hop
  change ((w.extractLsb' 0 16).extractLsb' 0 2 != 3#2) = false
  simp [heq]

private theorem auipcWord_toNat (hi20 : BitVec 20) :
    (auipcWord hi20).toNat = hi20.toNat * 4096 + 0x97 := by
  have h1 : (auipcWord hi20).toNat = (hi20.setWidth 32 <<< 12).toNat ||| 0x97 := rfl
  have h2 : (hi20.setWidth 32 <<< 12).toNat = hi20.toNat * 4096 := by
    have hlt : hi20.toNat < 2 ^ 20 := hi20.isLt
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
    rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  rw [h1, h2]
  simpa using or_add_of_lt (a := hi20.toNat) (b := 0x97) (k := 12) (by omega)

private theorem jalrWord_toNat (lo12 : BitVec 12) :
    (jalrWord lo12).toNat = lo12.toNat * 1048576 + 0x80e7 := by
  have hdisj : (jalrWord lo12).toNat = (lo12.signExtend 32 <<< 20).toNat ||| 0x80e7 := rfl
  have hsh : (lo12.signExtend 32 <<< 20).toNat = lo12.toNat * 1048576 := by
    have hlt : lo12.toNat < 4096 := lo12.isLt
    rw [BitVec.toNat_shiftLeft]
    have hse0 : BitVec.setWidth 12 (lo12.signExtend 32) = lo12 := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      simp [BitVec.getElem_setWidth, BitVec.getElem_signExtend, hi, show i < 32 by omega]
    have hse : (lo12.signExtend 32).toNat % 4096 = lo12.toNat := by
      have h' := congrArg BitVec.toNat hse0
      simpa [BitVec.toNat_setWidth, show (2 ^ 12 : Nat) = 4096 by decide] using h'
    have hmul : (lo12.signExtend 32).toNat * 2 ^ 20 =
        ((lo12.signExtend 32).toNat <<< 20) := (Nat.shiftLeft_eq _ 20).symm
    have hmod : ((lo12.signExtend 32).toNat <<< 20) % 2 ^ 32 = lo12.toNat * 2 ^ 20 := by
      rw [← hmul]
      calc
        ((lo12.signExtend 32).toNat * 2 ^ 20) % 2 ^ 32
            = ((lo12.signExtend 32).toNat * 2 ^ 20) % (4096 * 2 ^ 20) := by
                rw [show (2 ^ 32 : Nat) = 4096 * 2 ^ 20 by decide]
        _ = ((lo12.signExtend 32).toNat % 4096) * 2 ^ 20 := by rw [Nat.mul_mod_mul_right]
        _ = lo12.toNat * 2 ^ 20 := by rw [hse]
    simpa [Nat.shiftLeft_eq] using hmod
  rw [hdisj, hsh]
  simpa using or_add_of_lt (a := lo12.toNat) (b := 0x80e7) (k := 20) (by omega)

private theorem auipc_extract_lt12 (hi20 : BitVec 20) (hi lo : Nat) (hlo : lo ≤ hi) (h : hi < 12) :
    Sail.BitVec.extractLsb (auipcWord hi20) hi lo =
      BitVec.ofNat (hi - lo + 1) (0x97 >>> lo) := by
  apply BitVec.eq_of_toNat_eq
  simp only [Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.extractLsb',
    BitVec.toNat_ofNat, auipcWord_toNat]
  have h1 : (hi20.toNat * 4096 + 0x97) >>> lo =
      hi20.toNat * 2 ^ (12 - lo) + (0x97 >>> lo) := by
    rw [Nat.shiftRight_eq_div_pow, show (4096 : Nat) = 2 ^ (12 - lo) * 2 ^ lo by
      rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]]
    rw [← Nat.mul_assoc, Nat.add_comm (hi20.toNat * 2 ^ (12 - lo) * 2 ^ lo),
      Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.shiftRight_eq_div_pow, Nat.add_comm]
  rw [h1]
  have hdiv : 2 ^ (hi - lo + 1) ∣ 2 ^ (12 - lo) := Nat.pow_dvd_pow 2 (by omega)
  rcases hdiv with ⟨q, hq⟩
  rw [hq, show hi20.toNat * (2 ^ (hi - lo + 1) * q) = 2 ^ (hi - lo + 1) * (hi20.toNat * q) by
    rw [Nat.mul_left_comm]]
  rw [Nat.mul_add_mod_self_left]

private theorem auipc_extract_31_12 (hi20 : BitVec 20) :
    Sail.BitVec.extractLsb (auipcWord hi20) 31 12 = hi20 := by
  apply BitVec.eq_of_toNat_eq
  simp only [Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.extractLsb',
    BitVec.toNat_ofNat, auipcWord_toNat]
  rw [Nat.shiftRight_eq_div_pow]
  have hlt : hi20.toNat < 2 ^ 20 := hi20.isLt
  have : (hi20.toNat * 4096 + 0x97) / 2 ^ 12 = hi20.toNat := by omega
  rw [this, Nat.mod_eq_of_lt hlt]

private theorem jalr_extract_lt20 (lo12 : BitVec 12) (hi lo : Nat) (hlo : lo ≤ hi) (h : hi < 20) :
    Sail.BitVec.extractLsb (jalrWord lo12) hi lo =
      BitVec.ofNat (hi - lo + 1) (0x80e7 >>> lo) := by
  apply BitVec.eq_of_toNat_eq
  simp only [Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.extractLsb',
    BitVec.toNat_ofNat, jalrWord_toNat]
  have h1 : (lo12.toNat * 1048576 + 0x80e7) >>> lo =
      lo12.toNat * 2 ^ (20 - lo) + (0x80e7 >>> lo) := by
    rw [Nat.shiftRight_eq_div_pow, show (1048576 : Nat) = 2 ^ (20 - lo) * 2 ^ lo by
      rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]]
    rw [← Nat.mul_assoc, Nat.add_comm (lo12.toNat * 2 ^ (20 - lo) * 2 ^ lo),
      Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.shiftRight_eq_div_pow, Nat.add_comm]
  rw [h1]
  have hdiv : 2 ^ (hi - lo + 1) ∣ 2 ^ (20 - lo) := Nat.pow_dvd_pow 2 (by omega)
  rcases hdiv with ⟨q, hq⟩
  rw [hq, show lo12.toNat * (2 ^ (hi - lo + 1) * q) = 2 ^ (hi - lo + 1) * (lo12.toNat * q) by
    rw [Nat.mul_left_comm]]
  rw [Nat.mul_add_mod_self_left]

private theorem jalr_extract_31_20 (lo12 : BitVec 12) :
    Sail.BitVec.extractLsb (jalrWord lo12) 31 20 = lo12 := by
  apply BitVec.eq_of_toNat_eq
  simp only [Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.extractLsb',
    BitVec.toNat_ofNat, jalrWord_toNat]
  rw [Nat.shiftRight_eq_div_pow]
  have hlt : lo12.toNat < 2 ^ 12 := lo12.isLt
  have : (lo12.toNat * 1048576 + 0x80e7) / 2 ^ 20 = lo12.toNat := by omega
  rw [this, Nat.mod_eq_of_lt hlt]

private theorem auipc_ne_11_0 (hi20 : BitVec 20) :
    (Sail.BitVec.extractLsb (auipcWord hi20) 11 0 == 0x017#12) = false := by
  rw [auipc_extract_lt12 hi20 11 0 (by omega) (by omega)]; rfl

private theorem auipc_ne_24595 (hi20 : BitVec 20) :
    (Sail.BitVec.extractLsb (auipcWord hi20) 14 0 == 24595#15) = false := by
  apply Bool.eq_false_iff.mpr; intro heq
  have h := congrArg (fun x => x.toNat % 4096) (beq_iff_eq.mp heq)
  simp only [Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.extractLsb',
    BitVec.toNat_ofNat, auipcWord_toNat] at h
  have h1 : 24595 % 2 ^ (14 - 0 + 1) % 4096 = 19 := by decide
  have h2 : (hi20.toNat * 4096 + 0x97) >>> 0 % 2 ^ (14 - 0 + 1) % 4096 = 0x97 := by
    have : 2 ^ (14 - 0 + 1) = 4096 * 8 := by decide
    rw [Nat.shiftRight_zero, this, Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right 4096 8)]
    omega
  rw [h1, h2] at h; omega

private theorem auipc_ne_32 (hi20 : BitVec 20) :
    (auipcWord hi20 == 0x0100000F#32) = false := by
  apply Bool.eq_false_iff.mpr; intro heq
  have h := congrArg (fun x => x.toNat % 4096) (beq_iff_eq.mp heq)
  have h0 : (0x0100000F#32 : BitVec 32).toNat % 4096 = 0xF := rfl
  rw [auipcWord_toNat, h0] at h; omega

private theorem auipc_ne_ntl (hi20 : BitVec 20) :
    (Sail.BitVec.extractLsb (auipcWord hi20) 19 0 == 0x00033#20) = false := by
  apply Bool.eq_false_iff.mpr; intro heq
  have h := congrArg (fun x => x.toNat % 4096) (beq_iff_eq.mp heq)
  simp only [Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.extractLsb',
    BitVec.toNat_ofNat, auipcWord_toNat] at h
  have h1 : 0x00033 % 2 ^ (19 - 0 + 1) % 4096 = 0x33 := by decide
  have h2 : (hi20.toNat * 4096 + 0x97) >>> 0 % 2 ^ (19 - 0 + 1) % 4096 = 0x97 := by
    have : 2 ^ (19 - 0 + 1) = 4096 * 256 := by decide
    rw [Nat.shiftRight_zero, this, Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right 4096 256)]
    omega
  rw [h1, h2] at h; omega

private theorem auipc_reg1 (hi20 : BitVec 20) :
    Sail.BitVec.extractLsb (auipcWord hi20) 11 7 = 1#5 := by
  rw [auipc_extract_lt12 hi20 11 7 (by omega) (by omega)]; rfl

private theorem auipc_op (hi20 : BitVec 20) :
    Sail.BitVec.extractLsb (auipcWord hi20) 6 0 = 0b0010111#7 := by
  rw [auipc_extract_lt12 hi20 6 0 (by omega) (by omega)]; rfl

private theorem jalr_ne_pause (lo12 : BitVec 12) :
    (jalrWord lo12 == 0x0100000F#32) = false := by
  apply Bool.eq_false_iff.mpr; intro heq
  have h := congrArg (fun x => x.toNat % 1048576) (beq_iff_eq.mp heq)
  have h0 : (0x0100000F#32 : BitVec 32).toNat % 1048576 = 0xF := rfl
  rw [jalrWord_toNat, h0] at h; omega

private theorem jalr_ne_lpad (lo12 : BitVec 12) :
    (Sail.BitVec.extractLsb (jalrWord lo12) 11 0 == 0x017#12) = false := by
  rw [jalr_extract_lt20 lo12 11 0 (by omega) (by omega)]; rfl

private theorem jalr_ne_24595 (lo12 : BitVec 12) :
    (Sail.BitVec.extractLsb (jalrWord lo12) 14 0 == 24595#15) = false := by
  rw [jalr_extract_lt20 lo12 14 0 (by omega) (by omega)]; rfl

private theorem jalr_ne_19_0 (lo12 : BitVec 12) :
    (Sail.BitVec.extractLsb (jalrWord lo12) 19 0 == 0x00033#20) = false := by
  rw [jalr_extract_lt20 lo12 19 0 (by omega) (by omega)]; rfl

private theorem jalr_rs1 (lo12 : BitVec 12) :
    Sail.BitVec.extractLsb (jalrWord lo12) 19 15 = 1#5 := by
  rw [jalr_extract_lt20 lo12 19 15 (by omega) (by omega)]; rfl

private theorem jalr_funct3 (lo12 : BitVec 12) :
    Sail.BitVec.extractLsb (jalrWord lo12) 14 12 = 0#3 := by
  rw [jalr_extract_lt20 lo12 14 12 (by omega) (by omega)]; rfl

private theorem jalr_rd (lo12 : BitVec 12) :
    Sail.BitVec.extractLsb (jalrWord lo12) 11 7 = 1#5 := by
  rw [jalr_extract_lt20 lo12 11 7 (by omega) (by omega)]; rfl

private theorem jalr_op (lo12 : BitVec 12) :
    Sail.BitVec.extractLsb (jalrWord lo12) 6 0 = 0x67#7 := by
  rw [jalr_extract_lt20 lo12 6 0 (by omega) (by omega)]; rfl

private theorem run_andM_bool (x y : SailM Bool) (s : SailMachine) :
    (andM x y).run s =
      match x.run s with
      | .ok true s1 => y.run s1
      | .ok false s1 => .ok false s1
      | .error e s1 => .error e s1 :=
  Helpers.run_andM x y s

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_auipc (hi20 : BitVec 20) (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode (auipcWord hi20)).run s = .ok (.Make_instruction_U (.UTYPE (hi20, .Regidx 1#5, .AUIPC))) s := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure,
    Helpers.run_pause_ok, run_zicfilp_off s b.bare, Helpers.run_encdec_reg_ok,
    show ∀ st, (encdec_uop_backwards 23#7).run st = .ok .AUIPC st from fun _ => rfl,
    auipc_ne_24595, auipc_ne_ntl, auipc_ne_32, auipc_ne_11_0,
    auipc_reg1, auipc_op, auipc_extract_31_12,
    Bool.and_false, ite_false, ite_true]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_jalr (lo12 : BitVec 12) (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode (jalrWord lo12)).run s = .ok (.Make_instruction_J (.JALR (lo12, .Regidx 1#5, .Regidx 1#5))) s := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure,
    Helpers.run_pause_ok, run_zicfilp_off s b.bare, Helpers.run_encdec_reg_ok,
    jalr_ne_24595, jalr_ne_19_0, jalr_ne_pause, jalr_ne_lpad,
    jalr_rs1, jalr_funct3, jalr_rd, jalr_op, jalr_extract_31_20,
    Bool.and_false, ite_false, ite_true]

private theorem dec_p0 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x7179#16).run s = .ok pInst0 s := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM_bool, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare,
    show sp = .Regidx 2#5 from rfl,
    show ∀ r q : BitVec 5, ((.Regidx r : regidx) != .Regidx q) = (r != q) from fun _ _ => rfl]

private theorem dec_p1 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0xf006#16).run s = .ok pInst1 s := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM_bool, Helpers.run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_p2 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0xe02e#16).run s = .ok pInst2 s := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM_bool, Helpers.run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_p3 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x002c#16).run s = .ok pInst3 s := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM_bool, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_p6 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x4285#16).run s = .ok pInst6 s := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM_bool, Helpers.run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_p7 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0xe816#16).run s = .ok pInst7 s := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM_bool, Helpers.run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_p8 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x0028#16).run s = .ok pInst8 s := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM_bool, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_p9 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x080c#16).run s = .ok pInst9 s := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM_bool, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_p10 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x6602#16).run s = .ok pInst10 s := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM_bool, Helpers.run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare,
    show zreg = .Regidx 0#5 from rfl,
    show ∀ r q : BitVec 5, ((.Regidx r : regidx) != .Regidx q) = (r != q) from fun _ _ => rfl]

private theorem dec_p13 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x7082#16).run s = .ok pInst13 s := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM_bool, Helpers.run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare,
    show zreg = .Regidx 0#5 from rfl,
    show ∀ r q : BitVec 5, ((.Regidx r : regidx) != .Regidx q) = (r != q) from fun _ _ => rfl]

private theorem dec_p14 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x6145#16).run s = .ok pInst14 s := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM_bool, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare,
    show sp = .Regidx 2#5 from rfl,
    show ∀ r q : BitVec 5, ((.Regidx r : regidx) != .Regidx q) = (r != q) from fun _ _ => rfl]

private theorem dec_jr (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x8082#16).run s = .ok pInst15 s := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM_bool, Helpers.run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare,
    show zreg = .Regidx 0#5 from rfl,
    show ∀ r q : BitVec 5, ((.Regidx r : regidx) != .Regidx q) = (r != q) from fun _ _ => rfl]

-- Callee 1 decode lemmas
private theorem dec_c1_0 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x1141#16).run s = .ok c1Inst0 s := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM_bool, Helpers.run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare,
    show zreg = .Regidx 0#5 from rfl,
    show ∀ r q : BitVec 5, ((.Regidx r : regidx) != .Regidx q) = (r != q) from fun _ _ => rfl]

private theorem dec_c1_1 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0xe006#16).run s = .ok c1Inst1 s := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM_bool, Helpers.run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_c1_2 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode 0x03050513#32).run s = .ok c1Inst2 s := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure,
    Helpers.run_pause_ok, run_zicfilp_off s b.bare, Helpers.run_encdec_reg_ok,
    Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_c1_5 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x6082#16).run s = .ok c1Inst5 s := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM_bool, Helpers.run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare,
    show zreg = .Regidx 0#5 from rfl,
    show ∀ r q : BitVec 5, ((.Regidx r : regidx) != .Regidx q) = (r != q) from fun _ _ => rfl]

private theorem dec_c1_6 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x0141#16).run s = .ok c1Inst6 s := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM_bool, Helpers.run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare,
    show zreg = .Regidx 0#5 from rfl,
    show ∀ r q : BitVec 5, ((.Regidx r : regidx) != .Regidx q) = (r != q) from fun _ _ => rfl]

-- Callee 3 decode lemmas
private theorem dec_c3_0 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x6110#16).run s = .ok c3Inst0 s := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM_bool, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_c3_1_mainnet (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x8215#16).run s = .ok (c3Inst1 .mainnet) s := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM_bool, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_c3_1_minimal (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x820d#16).run s = .ok (c3Inst1 .minimal) s := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM_bool, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_c3_2 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0xe190#16).run s = .ok c3Inst2 s := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM_bool, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_c3_3 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x4501#16).run s = .ok c3Inst3 s := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM_bool, Helpers.run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

-- Callee 2 decode lemmas
private theorem dec_c2_0 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x6114#16).run s = .ok c2Inst0 s := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM_bool, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_c2_1 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x6198#16).run s = .ok c2Inst1 s := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM_bool, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_c2_2 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x4781#16).run s = .ok c2Inst2 s := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM_bool, Helpers.run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_c2_3 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode 0x00d77463#32).run s = .ok c2Inst3 s := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, Helpers.run_encdec_reg_ok,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb,
    encdec_bop_backwards, Helpers.run_pause_ok, run_zicfilp_off s b.bare, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_c2_4 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode 0x40e687b3#32).run s = .ok c2Inst4 s := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, Helpers.run_encdec_reg_ok,
    Sail.BitVec.extractLsb, BitVec.extractLsb,
    Helpers.run_pause_ok, run_zicfilp_off s b.bare, ite_false, ite_true]
  rfl

private theorem dec_c2_5 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0xe21c#16).run s = .ok c2Inst5 s := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM_bool, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem read16_of_mem (s : CPU) (base : Addr) (textBytes : Nat) (byteAt : Nat → BitVec 8)
    (off : Nat) (hoff : off + 1 < textBytes)
    (hMem : ∀ i < textBytes, s.mem (base + BitVec.ofNat 64 i) = byteAt i) :
    readValue s.mem (base + BitVec.ofNat 64 off) 2 =
      ((byteAt (off + 1)).append (byteAt off)) :=
  readValue_code_2 s base textBytes byteAt off hoff hMem

private theorem read32_of_mem (s : CPU) (base : Addr) (textBytes : Nat) (byteAt : Nat → BitVec 8)
    (off : Nat) (hoff : off + 3 < textBytes)
    (hMem : ∀ i < textBytes, s.mem (base + BitVec.ofNat 64 i) = byteAt i) :
    readValue s.mem (base + BitVec.ofNat 64 off) 4 =
      ((((byteAt (off + 3)).append (byteAt (off + 2))).append
        (byteAt (off + 1))).append (byteAt off)) :=
  readValue_code_4 s base textBytes byteAt off hoff hMem

private theorem canReadSpan_of_forall {canRead : Addr → Nat → Bool}
    (a : Addr) (n : Nat) (h : ∀ j < n, canRead (a + BitVec.ofNat 64 j) 1 = true) :
    canReadSpan canRead a n = true := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    simp only [canReadSpan, Bool.and_eq_true]
    refine ⟨by simpa [BitVec.add_zero] using h 0 (Nat.zero_lt_succ n),
      ih (a + 1#64) fun j hj => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact h (1 + j) (by omega)⟩

private theorem mod2_of_mod4_even {base : Addr} (h4 : base.toNat % 4 = 0)
    {off : Nat} (hwrap : base.toNat + off < 2 ^ 64) (ho : off % 2 = 0) :
    (base + BitVec.ofNat 64 off).toNat % 2 = 0 := by
  have hlt1 : off < 2 ^ 64 := by omega
  have hlt2 : base.toNat + off % 2 ^ 64 < 2 ^ 64 := by rw [Nat.mod_eq_of_lt hlt1]; exact hwrap
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt2, Nat.mod_eq_of_lt hlt1]
  omega

private theorem is_aligned4_false_of_mod4_eq2 {a : Addr} (h2 : a.toNat % 4 = 2) :
    is_aligned_vaddr (.Virtaddr a) 4 = false := by
  simp only [is_aligned_vaddr, Sail.BitVec.toNatInt]
  have ht : (Int.ofNat a.toNat).tmod (↑(4 : Nat) : Int) = Int.ofNat (a.toNat % 4) :=
    Int.ofNat_tmod a.toNat 4
  rw [ht, h2]; decide

private theorem mod4_eq2_of_base {base : Addr} (h4 : base.toNat % 4 = 0)
    {off : Nat} (hwrap : base.toNat + off < 2 ^ 64) (ho : off % 4 = 2) :
    (base + BitVec.ofNat 64 off).toNat % 4 = 2 := by
  have hlt1 : off < 2 ^ 64 := by omega
  have hlt2 : base.toNat + off % 2 ^ 64 < 2 ^ 64 := by rw [Nat.mod_eq_of_lt hlt1]; exact hwrap
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt2, Nat.mod_eq_of_lt hlt1]
  omega

private theorem mod4_eq0_of_base {base : Addr} (h4 : base.toNat % 4 = 0)
    {off : Nat} (hwrap : base.toNat + off < 2 ^ 64) (ho : off % 4 = 0) :
    (base + BitVec.ofNat 64 off).toNat % 4 = 0 := by
  have hlt1 : off < 2 ^ 64 := by omega
  have hlt2 : base.toNat + off % 2 ^ 64 < 2 ^ 64 := by rw [Nat.mod_eq_of_lt hlt1]; exact hwrap
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt2, Nat.mod_eq_of_lt hlt1]
  omega

private theorem span_from_base {canRead : Addr → Nat → Bool}
    (base : Addr) (off len lim : Nat) (_hwrap : base.toNat + off + lim ≤ 2 ^ 64)
    (hCR : ∀ i < len, canRead (base + BitVec.ofNat 64 i) 1 = true)
    (hle : off + lim ≤ len) :
    canReadSpan canRead (base + BitVec.ofNat 64 off) lim = true := by
  apply canReadSpan_of_forall
  intro j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact hCR (off + j) (by omega)

private theorem cpu_with_pc_reg (s : CPU) (p : Addr) (r : Reg) :
    ({ s with pc := p } : CPU).reg r = s.reg r := rfl

private theorem cpu_with_pc_mem (s : CPU) (p : Addr) :
    ({ s with pc := p } : CPU).mem = s.mem := rfl

private theorem cpuAdvance_mem (s : CPU) (n : Nat) :
    (cpuAdvance s n).mem = s.mem := rfl

private theorem cpuAdvance_reg (s : CPU) (n : Nat) (r : Reg) :
    (cpuAdvance s n).reg r = s.reg r := rfl

private theorem access0_of_mod2_local {a : Addr} (h : a.toNat % 2 = 0) :
    Sail.BitVec.access a 0 = 0#1 := by
  have hpc0 : a[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]; simp [h]
  exact congrArg BitVec.ofBool hpc0

private theorem sail_update_even (target : Addr) (h : target.toNat % 2 = 0) :
    Sail.BitVec.update target 0 0#1 = target := by
  have h0 : target[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]; simp [h]
  apply BitVec.eq_of_getElem_eq
  intro i hi
  by_cases hne : i = 0
  · subst hne; simp [Sail.BitVec.update, Sail.BitVec.updateSubrange', h0]
  · have hmask : (18446744073709551614#64 : BitVec 64)[i] = true := by
      have h1 : (18446744073709551614#64 : BitVec 64) = ~~~(1#64 : BitVec 64) := by decide
      rw [h1, BitVec.getElem_not, BitVec.getElem_eq_testBit_toNat]
      have htb : Nat.testBit 1 i = false := by
        cases i with
        | zero => contradiction
        | succ n => simp [Nat.testBit_succ]
      change Nat.testBit 1 i = false at htb
      simp [htb]
    simp [Sail.BitVec.update, Sail.BitVec.updateSubrange', hmask]

private theorem isRVC_of_low3 (b1 b0 : BitVec 8) (h : b0.toNat % 4 = 3) :
    isRVC (b1.append b0) = false := by
  have hextr : Sail.BitVec.extractLsb (b1.append b0) 1 0 = 3#2 := by
    apply BitVec.eq_of_toNat_eq
    change (BitVec.extractLsb' 0 2 (b1 ++ b0)).toNat = 3
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_zero,
      BitVec.toNat_append, Nat.shiftLeft_eq]
    have hlt : b0.toNat < 2 ^ 8 := b0.isLt
    rw [or_add_of_lt hlt]
    omega
  dsimp only [isRVC, Functions.not]
  rw [hextr]
  rfl

private theorem isRVC_of_low_ne3 (b1 b0 : BitVec 8) (h : b0.toNat % 4 ≠ 3) :
    isRVC (b1.append b0) = true := by
  have hne : Sail.BitVec.extractLsb (b1.append b0) 1 0 ≠ 3#2 := by
    intro heq
    have hnat := congrArg BitVec.toNat heq
    change (BitVec.extractLsb' 0 2 (b1 ++ b0)).toNat = (3#2 : BitVec 2).toNat at hnat
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_zero,
      BitVec.toNat_append, Nat.shiftLeft_eq] at hnat
    have hlt : b0.toNat < 2 ^ 8 := b0.isLt
    rw [or_add_of_lt hlt] at hnat
    have hpow2 : (2 ^ 2 : Nat) = 4 := rfl
    have hpow8 : (2 ^ 8 : Nat) = 256 := rfl
    rw [hpow2, hpow8] at hnat
    omega
  dsimp only [isRVC, Functions.not]
  cases hcmp : (Sail.BitVec.extractLsb (b1.append b0) 1 0 == 3#2)
  · rfl
  · exact absurd (beq_iff_eq.mp hcmp) hne

private theorem signExtend_auipc_shift (hi20 : BitVec 20) :
    (hi20 +++ 0#12).signExtend 64 = hi20.signExtend 64 <<< 12 := by
  have hmsb : (hi20 +++ 0#12).msb = hi20.msb := by
    rw [BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_getLsbD_last]
    change (hi20.append 0#12).getLsbD 31 = hi20.getLsbD 19
    rw [getLsbD_bvAppend]
    simp
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  change (BitVec.signExtend 64 (hi20.append 0#12)).getLsbD k =
    (BitVec.signExtend 64 hi20 <<< 12).getLsbD k
  simp only [BitVec.getLsbD_signExtend, BitVec.getLsbD_shiftLeft, getLsbD_bvAppend]
  by_cases h12 : k < 12
  · have hlt32 : k < 32 := by omega
    simp [hk, h12, hlt32]
  · by_cases h32 : k < 32
    · have hsub : k - 12 < 20 := by omega
      have hk64 : k - 12 < 64 := by omega
      simp [hk, h12, h32, hsub, hk64]
    · have hge20 : ¬(k - 12 < 20) := by omega
      have hk64 : k - 12 < 64 := by omega
      have hnot32 : ¬(k < 20 + 12) := by omega
      simp [hk, h12, hnot32, hge20, hk64, hmsb]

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
      StateAgrees canRead m' { cpuAdvance s bytes with mem := memWrite64 s.mem a v } := by
  intro a v
  let pc := (cpuAdvance s bytes).pc
  let next := setNextPC m pc
  have boardNext := board.of_system (SystemRegistersAgree.setNextPC m pc)
  have regsNext := agree.regs.next pc
  have ramNext := agree.ram.of_mem_eq (after := next) rfl
  obtain ⟨written, hexec, hregs, hram'⟩ :=
    execute_STORE8_RAM next s src base imm boardNext regsNext ramNext win aligned
  refine ⟨setPC written pc, ?_, ?_, ⟨?_, ?_⟩⟩
  · dsimp only [next, pc] at hexpand hexec
    simp only [retireScalar, run_bind, run_get_arch_pc m s agree.regs, run_set_next_pc, ← cpuAdvance_pc]
    simp only [hexpand, run_bind, hexec, run_pure]
    dsimp only [pc]
    rw [run_tick_pc _ (cpuAdvance s bytes).pc (by rw [hregs]; exact lookup_setNextPC m _)]
  · exact (boardNext.of_regs_eq hregs).of_system (SystemRegistersAgree.setPC written pc)
  · exact ⟨((SailData.RegistersAgree.of_regs_eq regsNext hregs).setPC pc).pc,
      ((SailData.RegistersAgree.of_regs_eq regsNext hregs).setPC pc).gprs⟩
  · exact hram'.of_mem_eq rfl

private theorem run_JALR_any (m : SailMachine) (s : CPU) (h : RegistersAgree m s)
    (board : ScalarBoard m) (imm : BitVec 12) (x d : Reg) (link : Addr)
    (hlink : m.regs.get? .nextPC = some link)
    (hx2 : (s.reg x + imm.signExtend 64).toNat % 2 = 0) :
    (executeSupported (.Make_instruction_J (.JALR (imm, .Regidx x, .Regidx d)))).run m =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m (s.reg x + imm.signExtend 64)) d link) := by
  let target := s.reg x + imm.signExtend 64
  have hMask : Sail.BitVec.update target 0 0#1 = target := sail_update_even target hx2
  have hJump := run_jump_to m target board.bare (access0_of_mod2_local hx2)
  have hcf := run_zicfilp_off m board.bare
  have hElp : (update_elp_state (.Regidx x)).run m = .ok () m := by
    simp [update_elp_state, hcf]
  change (execute_JALR imm (.Regidx x) (.Regidx d)).run m = _
  unfold execute_JALR
  simp [run_map, hElp, get_next_pc, sign_extend, Sail.BitVec.signExtend,
    run_readGpr _ _ h, run_readRegister _ hlink, hMask, hJump, run_writeGpr, target]

private theorem retire_jalr {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (agree : StateAgrees canRead m s) (board : ScalarBoard m)
    (bytes : Nat) (imm : BitVec 12) (x d : Reg)
    (hx2 : (s.reg x + imm.signExtend 64).toNat % 2 = 0) :
    let link := (cpuAdvance s bytes).pc
    let target := s.reg x + imm.signExtend 64
    ∃ m', (retireScalar bytes (.Make_instruction_J (.JALR (imm, .Regidx x, .Regidx d)))).run m = .ok true m' ∧
      ScalarBoard m' ∧
      StateAgrees canRead m' { cpuPut s d link with pc := target } := by
  intro link target
  let next := setNextPC m link
  have hboardNext := board.of_system (SystemRegistersAgree.setNextPC m link)
  have hregsNext := agree.regs.next link
  have hlink : next.regs.get? .nextPC = some link := lookup_setNextPC m link
  have hexec := run_JALR_any next s hregsNext hboardNext imm x d link hlink hx2
  let written := writeGpr (setNextPC next target) d link
  have hnextT : written.regs.get? .nextPC = some target := by
    rw [lookup_writeGpr_nextPC (setNextPC next target) d link]
    exact lookup_setNextPC next target
  have hboardW : ScalarBoard written :=
    (hboardNext.of_system (SystemRegistersAgree.setNextPC next target)).of_system
      (SystemRegistersAgree.writeGpr _ d link)
  have hregsNT : RegistersAgree (setNextPC next target) s :=
    hregsNext.next target
  have hregsW : RegistersAgree written (cpuPut s d link) :=
    Helpers.RegistersAgree.writeGpr hregsNT d link
  have hregsFinal : RegistersAgree (setPC written target) { cpuPut s d link with pc := target } :=
    ⟨(hregsW.setPC target).pc, (hregsW.setPC target).gprs⟩
  refine ⟨setPC written target, ?_, ?_, ⟨hregsFinal, ?_⟩⟩
  · simp only [retireScalar, run_bind, run_get_arch_pc m s agree.regs, run_set_next_pc, ← cpuAdvance_pc]
    simp only [next, link] at hexec ⊢
    simp only [hexec]
    change (do tick_pc (); pure true).run written = .ok true (setPC written target)
    rw [run_bind, run_tick_pc written target hnextT]
    rfl
  · exact hboardW.of_system (SystemRegistersAgree.setPC written target)
  · rw [cpu_with_pc_mem, cpuPut_mem]
    have hmem : (setPC written target).mem = m.mem := by
      dsimp only [written, next]
      simp only [setPC, setNextPC, writeGpr]
      split <;> rfl
    exact agree.ram.of_mem_eq hmem

/-! ## Generic 2-byte and 4-byte Step Helpers -/

private theorem step_rvc_gpr {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (base : Addr) (textLen : Nat) (byteAt : Nat → BitVec 8)
    (off : Nat) (hoff : off + 1 < textLen)
    (hWin : RAMWindow base textLen) (hBase4 : base.toNat % 4 = 0) (ho2 : off % 2 = 0)
    (hSpan2 : canReadSpan canRead s.pc 2 = true)
    (hSpan4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true)
    (hCode : ∀ i < textLen, s.mem (base + BitVec.ofNat 64 i) = byteAt i)
    (hPc : s.pc = base + BitVec.ofNat 64 off)
    (hw16 : BitVec 16) (hbytes : (byteAt (off + 1)).append (byteAt off) = hw16)
    (hrvc : isRVC hw16 = true)
    (inst exp : instruction) (rd : Reg) (val : Addr)
    (hdec : (ext_decode_compressed hw16).run m = .ok inst m)
    (hexpand : (executeSupported inst).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp) (setNextPC m (cpuAdvance s 2).pc))
    (hexec : (executeSupported exp).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m (cpuAdvance s 2).pc) rd val)
)
    (hOk4 : off % 4 = 0 → off + 4 ≤ textLen := by omega) :
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuPut (cpuAdvance s 2) rd val) := by
  have hm2 : s.pc.toNat % 2 = 0 := by rw [hPc]; exact mod2_of_mod4_even hBase4 (by have := hWin.noWrap; omega) ho2
  have hWin2 : RAMWindow s.pc 2 := by rw [hPc]; exact hWin.offset (by omega)
  have hWin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun h => by
    have h4 : s.pc.toNat % 4 = 0 := by
      simp only [is_aligned_vaddr, Sail.BitVec.toNatInt, beq_iff_eq] at h
      have h0 := (Int.ofNat_tmod s.pc.toNat 4).symm
      change (↑s.pc.toNat : Int).tmod (↑(4 : Nat) : Int) = 0 at h; rw [h0] at h; exact Int.ofNat.inj h
    have hNat : s.pc.toNat = base.toNat + off := by
      rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by have := hWin.noWrap; omega), Nat.mod_eq_of_lt (by have := hWin.noWrap; omega)]
    have hRem : off % 4 = 0 := by omega
    have hle : off + 4 ≤ textLen := hOk4 hRem
    rw [hPc]; exact hWin.offset hle
  have hread : readValue s.mem s.pc 2 = hw16 := by
    rw [hPc, read16_of_mem s base textLen byteAt off hoff hCode, hbytes]
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_gpr_expanded m s hAgree hBoard 2 inst exp rd val hexpand hexec
  exact ⟨m', stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4 (fun _ => hSpan2) hSpan4 hw16 hread hrvc inst hdec hret, hboard', hagree'⟩

private theorem step_rvc_load8 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (base : Addr) (textLen : Nat) (byteAt : Nat → BitVec 8)
    (off : Nat) (hoff : off + 1 < textLen)
    (hWin : RAMWindow base textLen) (hBase4 : base.toNat % 4 = 0) (ho2 : off % 2 = 0)
    (hSpan2 : canReadSpan canRead s.pc 2 = true)
    (hSpan4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true)
    (hCode : ∀ i < textLen, s.mem (base + BitVec.ofNat 64 i) = byteAt i)
    (hPc : s.pc = base + BitVec.ofNat 64 off)
    (hw16 : BitVec 16) (hbytes : (byteAt (off + 1)).append (byteAt off) = hw16)
    (hrvc : isRVC hw16 = true)
    (inst : instruction) (lbase rd : Reg) (imm : BitVec 12)
    (hdec : (ext_decode_compressed hw16).run m = .ok inst m)
    (hexpand : (executeSupported inst).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs (.Make_instruction_L (.LOAD (imm, .Regidx lbase, .Regidx rd, false, 8))))
        (setNextPC m (cpuAdvance s 2).pc))
    (hWinL : RAMWindow (s.reg lbase + imm.signExtend 64) 8)
    (hAlignL : (s.reg lbase + imm.signExtend 64).toNat % 8 = 0)
    (hCanL : canReadSpan canRead (s.reg lbase + imm.signExtend 64) 8 = true
)
    (hOk4 : off % 4 = 0 → off + 4 ≤ textLen := by omega) :
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuPut (cpuAdvance s 2) rd (read64Mem s.mem (s.reg lbase + imm.signExtend 64))) := by
  have hm2 : s.pc.toNat % 2 = 0 := by rw [hPc]; exact mod2_of_mod4_even hBase4 (by have := hWin.noWrap; omega) ho2
  have hWin2 : RAMWindow s.pc 2 := by rw [hPc]; exact hWin.offset (by omega)
  have hWin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun h => by
    have h4 : s.pc.toNat % 4 = 0 := by
      simp only [is_aligned_vaddr, Sail.BitVec.toNatInt, beq_iff_eq] at h
      have h0 := (Int.ofNat_tmod s.pc.toNat 4).symm
      change (↑s.pc.toNat : Int).tmod (↑(4 : Nat) : Int) = 0 at h; rw [h0] at h; exact Int.ofNat.inj h
    have hNat : s.pc.toNat = base.toNat + off := by
      rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by have := hWin.noWrap; omega), Nat.mod_eq_of_lt (by have := hWin.noWrap; omega)]
    have hRem : off % 4 = 0 := by omega
    have hle : off + 4 ≤ textLen := hOk4 hRem
    rw [hPc]; exact hWin.offset hle
  have hread : readValue s.mem s.pc 2 = hw16 := by
    rw [hPc, read16_of_mem s base textLen byteAt off hoff hCode, hbytes]
  let exp := instruction.Make_instruction_L (.LOAD (imm, .Regidx lbase, .Regidx rd, false, 8))
  have hboardNext := hBoard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 2).pc)
  have hramNext := hAgree.ram.of_mem_eq (after := setNextPC m (cpuAdvance s 2).pc) rfl
  have hex := execute_LOAD8_RAM (canRead := canRead) (setNextPC m (cpuAdvance s 2).pc) s
    lbase rd imm hboardNext (hAgree.regs.next _) hramNext hWinL hAlignL hCanL
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_gpr_expanded m s hAgree hBoard 2 inst exp rd _ hexpand hex
  exact ⟨m', stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4 (fun _ => hSpan2) hSpan4 hw16 hread hrvc inst hdec hret, hboard', hagree'⟩

private theorem step_rvc_store8 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (base : Addr) (textLen : Nat) (byteAt : Nat → BitVec 8)
    (off : Nat) (hoff : off + 1 < textLen)
    (hWin : RAMWindow base textLen) (hBase4 : base.toNat % 4 = 0) (ho2 : off % 2 = 0)
    (hSpan2 : canReadSpan canRead s.pc 2 = true)
    (hSpan4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true)
    (hCode : ∀ i < textLen, s.mem (base + BitVec.ofNat 64 i) = byteAt i)
    (hPc : s.pc = base + BitVec.ofNat 64 off)
    (hw16 : BitVec 16) (hbytes : (byteAt (off + 1)).append (byteAt off) = hw16)
    (hrvc : isRVC hw16 = true)
    (inst : instruction) (src sbase : Reg) (imm : BitVec 12)
    (hdec : (ext_decode_compressed hw16).run m = .ok inst m)
    (hexpand : (executeSupported inst).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs (.Make_instruction_S (.STORE (imm, .Regidx src, .Regidx sbase, 8))))
        (setNextPC m (cpuAdvance s 2).pc))
    (hWinS : RAMWindow (s.reg sbase + imm.signExtend 64) 8)
    (hAlignS : (s.reg sbase + imm.signExtend 64).toNat % 8 = 0
)
    (hOk4 : off % 4 = 0 → off + 4 ≤ textLen := by omega) :
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧
      StateAgrees canRead m' { cpuAdvance s 2 with mem := memWrite64 s.mem (s.reg sbase + imm.signExtend 64) (s.reg src) } := by
  have hm2 : s.pc.toNat % 2 = 0 := by rw [hPc]; exact mod2_of_mod4_even hBase4 (by have := hWin.noWrap; omega) ho2
  have hWin2 : RAMWindow s.pc 2 := by rw [hPc]; exact hWin.offset (by omega)
  have hWin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun h => by
    have h4 : s.pc.toNat % 4 = 0 := by
      simp only [is_aligned_vaddr, Sail.BitVec.toNatInt, beq_iff_eq] at h
      have h0 := (Int.ofNat_tmod s.pc.toNat 4).symm
      change (↑s.pc.toNat : Int).tmod (↑(4 : Nat) : Int) = 0 at h; rw [h0] at h; exact Int.ofNat.inj h
    have hNat : s.pc.toNat = base.toNat + off := by
      rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by have := hWin.noWrap; omega), Nat.mod_eq_of_lt (by have := hWin.noWrap; omega)]
    have hRem : off % 4 = 0 := by omega
    have hle : off + 4 ≤ textLen := hOk4 hRem
    rw [hPc]; exact hWin.offset hle
  have hread : readValue s.mem s.pc 2 = hw16 := by
    rw [hPc, read16_of_mem s base textLen byteAt off hoff hCode, hbytes]
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_store_8_expanded m s hAgree hBoard 2 inst src sbase imm hWinS hAlignS hexpand
  exact ⟨m', stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4 (fun _ => hSpan2) hSpan4 hw16 hread hrvc inst hdec hret, hboard', hagree'⟩

private theorem step_rvc_jr {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (base : Addr) (textLen : Nat) (byteAt : Nat → BitVec 8)
    (off : Nat) (hoff : off + 1 < textLen)
    (hWin : RAMWindow base textLen) (hBase4 : base.toNat % 4 = 0) (ho2 : off % 2 = 0)
    (hSpan2 : canReadSpan canRead s.pc 2 = true)
    (hSpan4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true)
    (hCode : ∀ i < textLen, s.mem (base + BitVec.ofNat 64 i) = byteAt i)
    (hPc : s.pc = base + BitVec.ofNat 64 off)
    (hbytes : (byteAt (off + 1)).append (byteAt off) = 0x8082#16)
    (hRa2 : (s.reg 1#5).toNat % 2 = 0
)
    (hOk4 : off % 4 = 0 → off + 4 ≤ textLen := by omega) :
    ∃ m', stepScalar.run m = .ok (some pInst15) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' { s with pc := s.reg 1#5 } := by
  have hm2 : s.pc.toNat % 2 = 0 := by rw [hPc]; exact mod2_of_mod4_even hBase4 (by have := hWin.noWrap; omega) ho2
  have hWin2 : RAMWindow s.pc 2 := by rw [hPc]; exact hWin.offset (by omega)
  have hWin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun h => by
    have h4 : s.pc.toNat % 4 = 0 := by
      simp only [is_aligned_vaddr, Sail.BitVec.toNatInt, beq_iff_eq] at h
      have h0 := (Int.ofNat_tmod s.pc.toNat 4).symm
      change (↑s.pc.toNat : Int).tmod (↑(4 : Nat) : Int) = 0 at h; rw [h0] at h; exact Int.ofNat.inj h
    have hNat : s.pc.toNat = base.toNat + off := by
      rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by have := hWin.noWrap; omega), Nat.mod_eq_of_lt (by have := hWin.noWrap; omega)]
    have hRem : off % 4 = 0 := by omega
    have hle : off + 4 ≤ textLen := hOk4 hRem
    rw [hPc]; exact hWin.offset hle
  have hread : readValue s.mem s.pc 2 = 0x8082#16 := by
    rw [hPc, read16_of_mem s base textLen byteAt off hoff hCode, hbytes]
  have hrvc : isRVC (0x8082#16 : BitVec 16) = true := by decide
  let exp : instruction := .Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5))
  have hexpand : (executeSupported pInst15).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp) (setNextPC m (cpuAdvance s 2).pc) := by
    dsimp only [executeSupported, executeScalar, pInst15, exp]; rfl
  have hexec := run_JALR_zero (setNextPC m (cpuAdvance s 2).pc) s (hAgree.regs.next _)
    (hBoard.of_system (SystemRegistersAgree.setNextPC m _)) 1#5 0#5 (cpuAdvance s 2).pc
    (lookup_setNextPC m _) hRa2
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_jump_expanded m s hAgree hBoard 2 pInst15 exp (s.reg 1#5) hexpand hexec
  exact ⟨m', stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4 (fun _ => hSpan2) hSpan4 0x8082#16 hread hrvc pInst15 (dec_jr m hBoard) hret, hboard', hagree'⟩

private theorem step_rvc_jr_win4 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (base : Addr) (textLen : Nat) (byteAt : Nat → BitVec 8)
    (off : Nat) (hoff : off + 1 < textLen)
    (hWin : RAMWindow base textLen) (hBase4 : base.toNat % 4 = 0) (ho2 : off % 2 = 0)
    (hSpan2 : canReadSpan canRead s.pc 2 = true)
    (hSpan4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true)
    (hCode : ∀ i < textLen, s.mem (base + BitVec.ofNat 64 i) = byteAt i)
    (hPc : s.pc = base + BitVec.ofNat 64 off)
    (hbytes : (byteAt (off + 1)).append (byteAt off) = 0x8082#16)
    (hRa2 : (s.reg 1#5).toNat % 2 = 0)
    (hWin4Of : off % 4 = 0 → RAMWindow s.pc 4) :
    ∃ m', stepScalar.run m = .ok (some pInst15) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' { s with pc := s.reg 1#5 } := by
  have hm2 : s.pc.toNat % 2 = 0 := by rw [hPc]; exact mod2_of_mod4_even hBase4 (by have := hWin.noWrap; omega) ho2
  have hWin2 : RAMWindow s.pc 2 := by rw [hPc]; exact hWin.offset (by omega)
  have hWin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun h => by
    have h4 : s.pc.toNat % 4 = 0 := by
      simp only [is_aligned_vaddr, Sail.BitVec.toNatInt, beq_iff_eq] at h
      have h0 := (Int.ofNat_tmod s.pc.toNat 4).symm
      change (↑s.pc.toNat : Int).tmod (↑(4 : Nat) : Int) = 0 at h; rw [h0] at h; exact Int.ofNat.inj h
    have hNat : s.pc.toNat = base.toNat + off := by
      rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by have := hWin.noWrap; omega), Nat.mod_eq_of_lt (by have := hWin.noWrap; omega)]
    exact hWin4Of (by omega)
  have hread : readValue s.mem s.pc 2 = 0x8082#16 := by
    rw [hPc, read16_of_mem s base textLen byteAt off hoff hCode, hbytes]
  have hrvc : isRVC (0x8082#16 : BitVec 16) = true := by decide
  let exp : instruction := .Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5))
  have hexpand : (executeSupported pInst15).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp) (setNextPC m (cpuAdvance s 2).pc) := by
    dsimp only [executeSupported, executeScalar, pInst15, exp]; rfl
  have hexec := run_JALR_zero (setNextPC m (cpuAdvance s 2).pc) s (hAgree.regs.next _)
    (hBoard.of_system (SystemRegistersAgree.setNextPC m _)) 1#5 0#5 (cpuAdvance s 2).pc
    (lookup_setNextPC m _) hRa2
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_jump_expanded m s hAgree hBoard 2 pInst15 exp (s.reg 1#5) hexpand hexec
  exact ⟨m', stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4 (fun _ => hSpan2) hSpan4 0x8082#16 hread hrvc pInst15 (dec_jr m hBoard) hret, hboard', hagree'⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000 in
private theorem step_base_auipc {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (base : Addr) (textLen : Nat) (byteAt : Nat → BitVec 8)
    (off : Nat) (hoff : off + 3 < textLen)
    (hWin : RAMWindow base textLen) (hBase4 : base.toNat % 4 = 0) (ho2 : off % 2 = 0)
    (hSpan4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true)
    (hSpan2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true)
    (hSpan2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true)
    (hCode : ∀ i < textLen, s.mem (base + BitVec.ofNat 64 i) = byteAt i)
    (hPc : s.pc = base + BitVec.ofNat 64 off)
    (hi20 : BitVec 20)
    (hb0 : byteAt off = (auipcWord hi20).extractLsb' 0 8)
    (hb1 : byteAt (off + 1) = (auipcWord hi20).extractLsb' 8 8)
    (hb2 : byteAt (off + 2) = (auipcWord hi20).extractLsb' 16 8)
    (hb3 : byteAt (off + 3) = (auipcWord hi20).extractLsb' 24 8) :
    ∃ m', stepScalar.run m = .ok (some (.Make_instruction_U (.UTYPE (hi20, .Regidx 1#5, .AUIPC)))) m' ∧
      ScalarBoard m' ∧
      StateAgrees canRead m' (cpuPut (cpuAdvance s 4) 1#5 (s.pc + (hi20 +++ 0#12).signExtend 64)) := by
  have hm2 : s.pc.toNat % 2 = 0 := by rw [hPc]; exact mod2_of_mod4_even hBase4 (by have := hWin.noWrap; omega) ho2
  have hWin4 : RAMWindow s.pc 4 := by rw [hPc]; exact hWin.offset (by omega)
  have hread4 : readValue s.mem s.pc 4 = auipcWord hi20 := by
    rw [hPc, read32_of_mem s base textLen byteAt off hoff hCode, hb0, hb1, hb2, hb3, word32_of_bytes]
  have hread2 : readValue s.mem s.pc 2 = (auipcWord hi20).extractLsb' 0 16 := by
    rw [hPc, read16_of_mem s base textLen byteAt off (by omega) hCode, hb0, hb1]
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [getLsbD_bvAppend, BitVec.getLsbD_extractLsb']
    by_cases hk8 : k < 8
    · simp [hk8, show k < 16 by omega]
    · simp [hk8, show k < 16 by omega, show k - 8 < 8 by omega, show 8 + (k - 8) = k by omega]
  have hrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hread2]
    change (((auipcWord hi20).extractLsb' 0 16).extractLsb' 0 2 != 3#2) = false
    have h01 : ((auipcWord hi20).extractLsb' 0 16).extractLsb' 0 2 = (auipcWord hi20).extractLsb' 0 2 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.getLsbD_extractLsb']
    have hop : (auipcWord hi20).extractLsb' 0 2 = 3#2 := by
      simpa [Sail.BitVec.extractLsb, BitVec.extractLsb] using auipc_extract_lt12 hi20 1 0 (by omega) (by omega)
    simp [h01, hop]
  let inst : instruction := .Make_instruction_U (.UTYPE (hi20, .Regidx 1#5, .AUIPC))
  have hexec := run_UTYPE_AUIPC (setNextPC m (cpuAdvance s 4).pc) s (hAgree.regs.next _) 1#5 hi20
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_gpr m s hAgree hBoard 4 inst 1#5 (s.pc + (hi20 +++ 0#12).signExtend 64) hexec
  exact ⟨m', stepScalar_base m m' s hAgree hBoard hm2 hWin4 hSpan4 hSpan2a hSpan2b
    (auipcWord hi20) hread4 hrvc inst (dec_auipc hi20 m hBoard) hret, hboard', hagree'⟩

private theorem step_base_jalr {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (base : Addr) (textLen : Nat) (byteAt : Nat → BitVec 8)
    (off : Nat) (hoff : off + 3 < textLen)
    (hWin : RAMWindow base textLen) (hBase4 : base.toNat % 4 = 0) (ho2 : off % 2 = 0)
    (hSpan4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true)
    (hSpan2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true)
    (hSpan2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true)
    (hCode : ∀ i < textLen, s.mem (base + BitVec.ofNat 64 i) = byteAt i)
    (hPc : s.pc = base + BitVec.ofNat 64 off)
    (lo12 : BitVec 12)
    (hb0 : byteAt off = (jalrWord lo12).extractLsb' 0 8)
    (hb1 : byteAt (off + 1) = (jalrWord lo12).extractLsb' 8 8)
    (hb2 : byteAt (off + 2) = (jalrWord lo12).extractLsb' 16 8)
    (hb3 : byteAt (off + 3) = (jalrWord lo12).extractLsb' 24 8)
    (hx2 : (s.reg 1#5 + lo12.signExtend 64).toNat % 2 = 0) :
    ∃ m', stepScalar.run m = .ok (some (.Make_instruction_J (.JALR (lo12, .Regidx 1#5, .Regidx 1#5)))) m' ∧
      ScalarBoard m' ∧
      StateAgrees canRead m' { cpuPut s 1#5 (cpuAdvance s 4).pc with pc := s.reg 1#5 + lo12.signExtend 64 } := by
  have hm2 : s.pc.toNat % 2 = 0 := by rw [hPc]; exact mod2_of_mod4_even hBase4 (by have := hWin.noWrap; omega) ho2
  have hWin4 : RAMWindow s.pc 4 := by rw [hPc]; exact hWin.offset (by omega)
  have hread4 : readValue s.mem s.pc 4 = jalrWord lo12 := by
    rw [hPc, read32_of_mem s base textLen byteAt off hoff hCode, hb0, hb1, hb2, hb3, word32_of_bytes]
  have hread2 : readValue s.mem s.pc 2 = (jalrWord lo12).extractLsb' 0 16 := by
    rw [hPc, read16_of_mem s base textLen byteAt off (by omega) hCode, hb0, hb1]
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [getLsbD_bvAppend, BitVec.getLsbD_extractLsb']
    by_cases hk8 : k < 8
    · simp [hk8, show k < 16 by omega]
    · simp [hk8, show k < 16 by omega, show k - 8 < 8 by omega, show 8 + (k - 8) = k by omega]
  have hrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hread2]
    change (((jalrWord lo12).extractLsb' 0 16).extractLsb' 0 2 != 3#2) = false
    have h01 : ((jalrWord lo12).extractLsb' 0 16).extractLsb' 0 2 = (jalrWord lo12).extractLsb' 0 2 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.getLsbD_extractLsb']
    have hop : (jalrWord lo12).extractLsb' 0 2 = 3#2 := by
      simpa [Sail.BitVec.extractLsb, BitVec.extractLsb] using jalr_extract_lt20 lo12 1 0 (by omega) (by omega)
    simp [h01, hop]
  let inst : instruction := .Make_instruction_J (.JALR (lo12, .Regidx 1#5, .Regidx 1#5))
  obtain ⟨m', hret, hboard', hagree'⟩ := retire_jalr m s hAgree hBoard 4 lo12 1#5 1#5 hx2
  exact ⟨m', stepScalar_base m m' s hAgree hBoard hm2 hWin4 hSpan4 hSpan2a hSpan2b
    (jalrWord lo12) hread4 hrvc inst (dec_jalr lo12 m hBoard) hret, hboard', hagree'⟩

private theorem step_base_addi {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (base : Addr) (textLen : Nat) (byteAt : Nat → BitVec 8)
    (off : Nat) (hoff : off + 3 < textLen)
    (hWin : RAMWindow base textLen) (hBase4 : base.toNat % 4 = 0) (ho2 : off % 2 = 0)
    (hSpan4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true)
    (hSpan2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true)
    (hSpan2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true)
    (hCode : ∀ i < textLen, s.mem (base + BitVec.ofNat 64 i) = byteAt i)
    (hPc : s.pc = base + BitVec.ofNat 64 off)
    (w32 : BitVec 32)
    (hb0 : byteAt off = w32.extractLsb' 0 8)
    (hb1 : byteAt (off + 1) = w32.extractLsb' 8 8)
    (hb2 : byteAt (off + 2) = w32.extractLsb' 16 8)
    (hb3 : byteAt (off + 3) = w32.extractLsb' 24 8)
    (hrvc : isRVC (w32.extractLsb' 0 16) = false)
    (inst : instruction) (hdec : (ext_decode w32).run m = .ok inst m)
    (rd : Reg) (val : Addr)
    (hexec : (executeSupported inst).run (setNextPC m (cpuAdvance s 4).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m (cpuAdvance s 4).pc) rd val)) :
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuPut (cpuAdvance s 4) rd val) := by
  have hm2 : s.pc.toNat % 2 = 0 := by rw [hPc]; exact mod2_of_mod4_even hBase4 (by have := hWin.noWrap; omega) ho2
  have hWin4 : RAMWindow s.pc 4 := by rw [hPc]; exact hWin.offset (by omega)
  have hread4 : readValue s.mem s.pc 4 = w32 := by
    rw [hPc, read32_of_mem s base textLen byteAt off hoff hCode, hb0, hb1, hb2, hb3, word32_of_bytes]
  have hread2 : readValue s.mem s.pc 2 = w32.extractLsb' 0 16 := by
    rw [hPc, read16_of_mem s base textLen byteAt off (by omega) hCode, hb0, hb1]
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [getLsbD_bvAppend, BitVec.getLsbD_extractLsb']
    by_cases hk8 : k < 8
    · simp [hk8, show k < 16 by omega]
    · simp [hk8, show k < 16 by omega, show k - 8 < 8 by omega, show 8 + (k - 8) = k by omega]
  obtain ⟨m', hret, hboard', hagree'⟩ := retire_gpr m s hAgree hBoard 4 inst rd val hexec
  exact ⟨m', stepScalar_base m m' s hAgree hBoard hm2 hWin4 hSpan4 hSpan2a hSpan2b
    w32 hread4 (hread2 ▸ hrvc) inst hdec hret, hboard', hagree'⟩

/-! ## Callee 1 + Callee 3 Execution (`c1_run`) -/

private theorem c3_memRead64_eq (mem : Lantern.Reference.Memory) (a : Addr) :
    _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.memRead64 mem a = read64Mem mem a := by
  have ha21 : a + 2#64 + 1#64 = a + 3#64 := by rw [BitVec.add_assoc]; rfl
  have ha41 : a + 4#64 + 1#64 = a + 5#64 := by rw [BitVec.add_assoc]; rfl
  have ha42 : a + 4#64 + 2#64 = a + 6#64 := by rw [BitVec.add_assoc]; rfl
  have ha61 : a + 6#64 + 1#64 = a + 7#64 := by rw [BitVec.add_assoc]; rfl
  simp only [_root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.memRead64, _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.memRead32, _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.memRead16, _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.memRead8,
    read64Mem, ha21, ha41, ha42, ha61]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hb : ∀ (x0 x1 x2 x3 x4 x5 x6 x7 : BitVec 8) (j : Nat), j < 64 →
      (BitVec.append (BitVec.append (BitVec.append x7 x6) (BitVec.append x5 x4))
        (BitVec.append (BitVec.append x3 x2) (BitVec.append x1 x0))).getLsbD j =
      ((((((((x7.append x6).append x5).append x4).append x3).append x2).append x1).append x0)).getLsbD j := by
    intro x0 x1 x2 x3 x4 x5 x6 x7 j hj
    simp only [getLsbD_bvAppend]
    have h_cases : j < 8 ∨ (8 ≤ j ∧ j < 16) ∨ (16 ≤ j ∧ j < 24) ∨ (24 ≤ j ∧ j < 32) ∨
        (32 ≤ j ∧ j < 40) ∨ (40 ≤ j ∧ j < 48) ∨ (48 ≤ j ∧ j < 56) ∨ (56 ≤ j ∧ j < 64) := by omega
    rcases h_cases with hc | hc | hc | hc | hc | hc | hc | hc
    · simp [show j < 8 by omega, show j < 16 by omega, show j < 32 by omega]
    · simp [show ¬(j < 8) by omega, show j < 16 by omega, show j < 32 by omega, show j - 8 < 8 by omega]
    · simp [show ¬(j < 8) by omega, show ¬(j < 16) by omega, show j < 32 by omega,
        show ¬(j - 8 < 8) by omega, show j - 8 - 8 < 8 by omega, show j - 16 = j - 8 - 8 by omega]
    · simp [show ¬(j < 8) by omega, show ¬(j < 16) by omega, show j < 32 by omega,
        show ¬(j - 8 < 8) by omega, show ¬(j - 8 - 8 < 8) by omega, show ¬(j - 16 < 8) by omega,
        show j - 8 - 8 - 8 < 8 by omega, show j - 16 - 8 = j - 8 - 8 - 8 by omega]
    · simp [show ¬(j < 8) by omega, show ¬(j < 32) by omega, show j - 32 < 16 by omega,
        show ¬(j - 8 < 8) by omega, show ¬(j - 8 - 8 < 8) by omega, show ¬(j - 8 - 8 - 8 < 8) by omega,
        show j - 32 < 8 by omega, show j - 8 - 8 - 8 - 8 = j - 32 by omega]
    · simp [show ¬(j < 8) by omega, show ¬(j < 32) by omega, show j - 32 < 16 by omega,
        show ¬(j - 8 < 8) by omega, show ¬(j - 8 - 8 < 8) by omega, show ¬(j - 8 - 8 - 8 < 8) by omega,
        show ¬(j - 8 - 8 - 8 - 8 < 8) by omega, show ¬(j - 32 < 8) by omega, show j - 32 - 8 < 8 by omega,
        show j - 8 - 8 - 8 - 8 - 8 = j - 32 - 8 by omega]
    · simp [show ¬(j < 8) by omega, show ¬(j < 32) by omega, show ¬(j - 32 < 16) by omega,
        show ¬(j - 8 < 8) by omega, show ¬(j - 8 - 8 < 8) by omega, show ¬(j - 8 - 8 - 8 < 8) by omega,
        show ¬(j - 8 - 8 - 8 - 8 < 8) by omega, show ¬(j - 8 - 8 - 8 - 8 - 8 < 8) by omega,
        show j - 32 - 16 < 8 by omega, show j - 8 - 8 - 8 - 8 - 8 - 8 = j - 32 - 16 by omega]
    · simp [show ¬(j < 8) by omega, show ¬(j < 32) by omega, show ¬(j - 32 < 16) by omega,
        show ¬(j - 8 < 8) by omega, show ¬(j - 8 - 8 < 8) by omega, show ¬(j - 8 - 8 - 8 < 8) by omega,
        show ¬(j - 8 - 8 - 8 - 8 < 8) by omega, show ¬(j - 8 - 8 - 8 - 8 - 8 < 8) by omega,
        show ¬(j - 8 - 8 - 8 - 8 - 8 - 8 < 8) by omega, show ¬(j - 32 - 16 < 8) by omega,
        show j - 8 - 8 - 8 - 8 - 8 - 8 - 8 = j - 32 - 16 - 8 by omega]
  exact hb _ _ _ _ _ _ _ _ i hi

set_option maxHeartbeats 1200000 in
private theorem c1_run_enter_c3 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (p : Preset)
    (c1Base c3Base : Addr) (hi3 : BitVec 20) (lo3 : BitVec 12) (raRet : Addr)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hWin1 : RAMWindow c1Base 24) (hAlign1 : c1Base.toNat % 4 = 0)
    (hCR1 : ∀ j < 24, canRead (c1Base + BitVec.ofNat 64 j) 1 = true)
    (hCode1 : ∀ i < _root_.Lantern.Models.RISCV64.lantern_get_current_epoch.bytes0.size,
      s.mem (c1Base + BitVec.ofNat 64 i) = _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.linkedByte hi3 lo3 i)
    (hWin3 : RAMWindow c3Base 12) (hAlign3 : c3Base.toNat % 4 = 0)
    (hCode3 : ∀ i < (_root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.presetBytes p).size,
      s.mem (c3Base + BitVec.ofNat 64 i) = (_root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.presetBytes p)[i]!.toBitVec)
    (hReach3 : (c1Base + 8#64 + (hi3.signExtend 64 <<< 12)) + lo3.signExtend 64 = c3Base)
    (hPc : s.pc = c1Base) (hRa : s.reg 1#5 = raRet)
    (hSpWin1 : RAMWindow (s.reg 2#5 - 16#64) 8) (hSpAlign1 : (s.reg 2#5 - 16#64).toNat % 8 = 0)
    (hSpDisjCode : ∀ addr, Within (s.reg 2#5 - 16#64).toNat 8 addr →
      ¬Within c1Base.toNat 24 addr ∧ ¬Within c3Base.toNat 10 addr) :
    ∃ m5 cs5 evs1,
      (∀ mPost sPost evsPost,
        _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.SailDWalk canRead 1 m5 cs5 mPost sPost evsPost →
        _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.SailDWalk canRead 0 m s mPost sPost (evs1 ++ evsPost)) ∧
      (∀ mPost sPost evsPost,
        SailDWalk canRead 2 m5 cs5 mPost sPost evsPost →
        SailDWalk canRead 1 m s mPost sPost (evs1 ++ evsPost)) ∧
      ScalarBoard m5 ∧ StateAgrees canRead m5 cs5 ∧
      cs5.pc = c3Base ∧ cs5.reg 1#5 = c1Base + BitVec.ofNat 64 16 ∧
      cs5.reg 2#5 = s.reg 2#5 - 16#64 ∧ cs5.reg 10#5 = s.reg 10#5 + 48#64 ∧
      cs5.reg 11#5 = s.reg 11#5 ∧
      (∀ i < 22, cs5.mem (c1Base + BitVec.ofNat 64 i) = _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.linkedByte hi3 lo3 i) ∧
      (∀ i < (_root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.presetBytes p).size,
        cs5.mem (c3Base + BitVec.ofNat 64 i) = (_root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.presetBytes p)[i]!.toBitVec) ∧
      read64Mem cs5.mem (s.reg 2#5 - 16#64) = raRet ∧
      evs1.length = 5 ∧
      evs1.filterMap Event.target = [c3Base] ∧
      (∀ ev ∈ evs1, ev.sp = s.reg 2#5 ∨ ev.sp = s.reg 2#5 - 16#64) ∧
      ((evs1.flatMap Event.accesses).filter fun da => da.write == false) = [] ∧
      ((evs1.flatMap Event.accesses).filter fun da => da.write == true) = [⟨true, s.reg 2#5 - 16#64, 8⟩] := by
  have hc1_sz : _root_.Lantern.Models.RISCV64.lantern_get_current_epoch.bytes0.size = 22 := rfl
  have hc3_sz : (_root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.presetBytes p).size = 10 := by cases p <;> rfl
  have hSub16 : s.reg 2#5 + (0x30#6 : BitVec 6).signExtend 64 = s.reg 2#5 - 16#64 := by
    rw [show (0x30#6 : BitVec 6).signExtend 64 = (-16#64 : BitVec 64) from by decide,
      ← BitVec.sub_eq_add_neg]
  have hAdd16 : (s.reg 2#5 - 16#64) + (0x10#6 : BitVec 6).signExtend 64 = s.reg 2#5 := by
    rw [show (0x10#6 : BitVec 6).signExtend 64 = 16#64 from by decide]; exact BitVec.sub_add_cancel _ _
  have hWin1' : RAMWindow c1Base 22 := by simpa [BitVec.add_zero] using hWin1.offset (k := 0) (size := 22) (by omega)
  have hSp1 : ∀ i < 24, (c1Base + BitVec.ofNat 64 i).toNat = c1Base.toNat + i := fun i hi => by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have := hWin1.noWrap; unfold Fits at this; omega), Nat.mod_eq_of_lt (by have := hWin1.noWrap; unfold Fits at this; omega)]
  have hSp3 : ∀ i < 12, (c3Base + BitVec.ofNat 64 i).toNat = c3Base.toNat + i := fun i hi => by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have := hWin3.noWrap; unfold Fits at this; omega), Nat.mod_eq_of_lt (by have := hWin3.noWrap; unfold Fits at this; omega)]
  -- Step c1.0: c.addi sp, -16
  obtain ⟨cs1, hcs1_val⟩ : ∃ cs1, cs1 = cpuStep s c1Inst0 := ⟨_, rfl⟩
  have hcs1_eq : cs1 = _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.cpuStep s c1Inst0 := by rw [hcs1_val]; rfl
  have hSpan1 : ∀ off lim, off + lim ≤ 24 →
      canReadSpan canRead (c1Base + BitVec.ofNat 64 off) lim = true := fun off lim hle =>
    span_from_base c1Base off 24 lim (by have := hWin1.noWrap; unfold Fits at this; omega) hCR1 hle
  have hCode1_0 : ∀ i < 22, s.mem (c1Base + BitVec.ofNat 64 i) = _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.linkedByte hi3 lo3 i := fun i hi => hCode1 i (hc1_sz ▸ hi)
  obtain ⟨m1, hm1, hb1, ha1⟩ := step_rvc_gpr m s hBoard hAgree c1Base 22 (_root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.linkedByte hi3 lo3)
    0 (by omega) hWin1' hAlign1 (by decide)
    (by rw [hPc]; simpa [BitVec.add_zero] using hSpan1 0 2 (by decide))
    (fun _ => by rw [hPc]; simpa [BitVec.add_zero] using hSpan1 0 4 (by decide))
    hCode1_0 (by rw [hPc, BitVec.add_zero]) 0x1141#16 (by simp [_root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.linkedByte]; decide) (by decide)
    c1Inst0 (.Make_instruction_I (.ITYPE ((0x30#6 : BitVec 6).signExtend 12, .Regidx 2#5, .Regidx 2#5, .ADDI)))
    2#5 (s.reg 2#5 + (0x30#6 : BitVec 6).signExtend 64)
    (dec_c1_0 m hBoard) (by dsimp only [executeSupported, executeScalar]; rfl)
    (by
      have he := exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (hAgree.regs.next _)
        ((0x30#6 : BitVec 6).signExtend 12) 2#5 2#5 .ADDI
      dsimp only at he
      rw [show ((0x30#6 : BitVec 6).signExtend 12).signExtend 64 = (0x30#6 : BitVec 6).signExtend 64 from by decide] at he
      exact he)
  have hcs1_def : cs1 = cpuPut (cpuAdvance s 2) 2#5 (s.reg 2#5 + (0x30#6 : BitVec 6).signExtend 64) := by
    rw [hcs1_val]; rfl
  have hcs1_pc : cs1.pc = c1Base + BitVec.ofNat 64 2 := by
    rw [hcs1_def]; dsimp only [cpuPut, cpuAdvance]; rw [hPc]; rfl
  have hcs1_sp : cs1.reg 2#5 = s.reg 2#5 - 16#64 := by
    rw [hcs1_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide)]; exact hSub16
  have hcs1_ra : cs1.reg 1#5 = raRet := by
    rw [hcs1_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg]; exact hRa
  have hcs1_a0 : cs1.reg 10#5 = s.reg 10#5 := by
    rw [hcs1_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg]
  have hcs1_a1 : cs1.reg 11#5 = s.reg 11#5 := by
    rw [hcs1_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg]
  have hcs1_mem : cs1.mem = s.mem := by rw [hcs1_def]; rfl
  have ha1' : StateAgrees canRead m1 cs1 := hcs1_def.symm ▸ ha1
  -- Step c1.1: c.sdsp ra, 0(sp)
  obtain ⟨cs2, hcs2_val⟩ : ∃ cs2, cs2 = cpuStep cs1 c1Inst1 := ⟨_, rfl⟩
  have hcs2_eq : cs2 = _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.cpuStep cs1 c1Inst1 := by rw [hcs2_val]; rfl
  have hWinS1 : RAMWindow (cs1.reg 2#5 + (0#12 : BitVec 12).signExtend 64) 8 := by
    rw [hcs1_sp, show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]; exact hSpWin1
  have hAlignS1 : (cs1.reg 2#5 + (0#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [hcs1_sp, show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]; exact hSpAlign1
  obtain ⟨m2, hm2, hb2, ha2⟩ := step_rvc_store8 m1 cs1 hb1 ha1' c1Base 22 (_root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.linkedByte hi3 lo3)
    2 (by omega) hWin1' hAlign1 (by decide)
    (by rw [hcs1_pc]; exact hSpan1 2 2 (by decide))
    (fun h => by
      rw [hcs1_pc] at h
      have hf := is_aligned4_false_of_mod4_eq2
        (mod4_eq2_of_base hAlign1 (off := 2) (by have := hWin1.noWrap; unfold Fits at this; omega) (by decide))
      rw [h] at hf; cases hf)
    (fun i hi => hcs1_mem ▸ hCode1_0 i hi) hcs1_pc 0xe006#16 (by simp [_root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.linkedByte]; decide) (by decide)
    c1Inst1 1#5 2#5 0#12 (dec_c1_1 m1 hb1)
    (by dsimp only [executeSupported, executeScalar]; rfl) hWinS1 hAlignS1
  have hcs2_def : cs2 = { cpuAdvance cs1 2 with mem := memWrite64 cs1.mem (cs1.reg 2#5) (cs1.reg 1#5) } := by
    rw [hcs2_val]; exact cpuStep_c1_1 cs1
  have ha2' : StateAgrees canRead m2 cs2 := by
    rw [hcs2_def]
    simpa only [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero] using ha2
  have hcs2_pc : cs2.pc = c1Base + BitVec.ofNat 64 4 := by
    rw [hcs2_def]; dsimp only [cpuAdvance]; rw [hcs1_pc, BitVec.add_assoc]; rfl
  have hcs2_sp : cs2.reg 2#5 = s.reg 2#5 - 16#64 := by
    change cs2.regs 2#5 = s.reg 2#5 - 16#64; rw [hcs2_def]; exact hcs1_sp
  have hcs2_a0 : cs2.reg 10#5 = s.reg 10#5 := by
    change cs2.regs 10#5 = s.reg 10#5; rw [hcs2_def]; exact hcs1_a0
  have hcs2_a1 : cs2.reg 11#5 = s.reg 11#5 := by
    change cs2.regs 11#5 = s.reg 11#5; rw [hcs2_def]; exact hcs1_a1
  have hcs2_mem_out : ∀ q, ¬Within (s.reg 2#5 - 16#64).toNat 8 q → cs2.mem q = s.mem q := fun q hq => by
    have hfit : (s.reg 2#5 - 16#64).toNat + 8 ≤ 2 ^ 64 := by have := hSpWin1.noWrap; omega
    have hmw : memWrite64 cs1.mem (cs1.reg 2#5) (cs1.reg 1#5) q = cs1.mem q := by
      rw [hcs1_sp]
      exact memWrite64_outside cs1.mem (s.reg 2#5 - 16#64) (cs1.reg 1#5) hfit q hq
    rw [hcs2_def]
    dsimp only
    rw [hmw, hcs1_mem]
  have hcs2_code1 : ∀ i < 22, cs2.mem (c1Base + BitVec.ofNat 64 i) = _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.linkedByte hi3 lo3 i := fun i hi => by
    rw [hcs2_mem_out _ (fun hw => (hSpDisjCode _ hw).1 (by unfold Within; rw [hSp1 i (by omega)]; omega))]; exact hCode1 i (hc1_sz ▸ hi)
  have hcs2_code3 : ∀ i < (_root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.presetBytes p).size, cs2.mem (c3Base + BitVec.ofNat 64 i) = (_root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.presetBytes p)[i]!.toBitVec := fun i hi => by
    have hi10 : i < 10 := by rw [hc3_sz] at hi; exact hi
    rw [hcs2_mem_out _ (fun hw => (hSpDisjCode _ hw).2 (by unfold Within; rw [hSp3 i (by omega)]; omega))]; exact hCode3 i hi
  -- Step c1.2: addi a0, a0, 48
  obtain ⟨cs3, hcs3_val⟩ : ∃ cs3, cs3 = cpuStep cs2 c1Inst2 := ⟨_, rfl⟩
  have hcs3_eq : cs3 = _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.cpuStep cs2 c1Inst2 := by rw [hcs3_val]; rfl
  obtain ⟨m3, hm3, hb3, ha3⟩ := step_base_addi m2 cs2 hb2 ha2' c1Base 22 (_root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.linkedByte hi3 lo3)
    4 (by omega) hWin1' hAlign1 (by decide)
    (fun _ => by rw [hcs2_pc]; exact hSpan1 4 4 (by decide))
    (fun _ => by rw [hcs2_pc]; exact hSpan1 4 2 (by decide))
    (fun _ => by rw [hcs2_pc, BitVec.add_assoc]; exact hSpan1 6 2 (by decide))
    hcs2_code1 hcs2_pc 0x03050513#32 rfl rfl rfl rfl (by decide)
    c1Inst2 (dec_c1_2 m2 hb2) 10#5 (cs2.reg 10#5 + (0x030#12 : BitVec 12).signExtend 64)
    (exec_ITYPE (setNextPC m2 (cpuAdvance cs2 4).pc) cs2 (ha2'.regs.next _) 0x030#12 10#5 10#5 .ADDI)
  have hcs3_def : cs3 = cpuPut (cpuAdvance cs2 4) 10#5 (cs2.reg 10#5 + (0x030#12 : BitVec 12).signExtend 64) := by
    rw [hcs3_val]; exact cpuStep_c1_2 cs2
  have hcs3_pc : cs3.pc = c1Base + BitVec.ofNat 64 8 := by
    rw [hcs3_def]; dsimp only [cpuPut, writeRegCpu, cpuAdvance]; rw [hcs2_pc, BitVec.add_assoc]; rfl
  have hcs3_sp : cs3.reg 2#5 = s.reg 2#5 - 16#64 := by
    rw [hcs3_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hcs2_sp]
  have hcs3_a0 : cs3.reg 10#5 = s.reg 10#5 + 48#64 := by
    rw [hcs3_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide), hcs2_a0,
      show (0x030#12 : BitVec 12).signExtend 64 = 48#64 from rfl]
  have hcs3_a1 : cs3.reg 11#5 = s.reg 11#5 := by
    rw [hcs3_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hcs2_a1]
  have hcs3_mem : cs3.mem = cs2.mem := by rw [hcs3_def]; rfl
  have ha3' : StateAgrees canRead m3 cs3 := hcs3_def.symm ▸ ha3
  -- Step c1.3: auipc ra, hi3
  obtain ⟨cs4, hcs4_val⟩ : ∃ cs4, cs4 = cpuStep cs3 (pInst4 hi3) := ⟨_, rfl⟩
  have hcs4_eq : cs4 = _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.cpuStep cs3 (pInst4 hi3) := by rw [hcs4_val]; rfl
  obtain ⟨m4, hm4, hb4, ha4⟩ := step_base_auipc m3 cs3 hb3 ha3' c1Base 22 (_root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.linkedByte hi3 lo3)
    8 (by omega) hWin1' hAlign1 (by decide)
    (fun _ => by rw [hcs3_pc]; exact hSpan1 8 4 (by decide))
    (fun _ => by rw [hcs3_pc]; exact hSpan1 8 2 (by decide))
    (fun _ => by rw [hcs3_pc, BitVec.add_assoc]; exact hSpan1 10 2 (by decide))
    (fun i hi => hcs3_mem ▸ hcs2_code1 i hi) hcs3_pc hi3
    (by simp [_root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.linkedByte, _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.auipcWord]; rfl)
    (by simp [_root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.linkedByte, _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.auipcWord]; rfl)
    (by simp [_root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.linkedByte, _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.auipcWord]; rfl)
    (by simp [_root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.linkedByte, _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.auipcWord]; rfl)
  have hcs4_def : cs4 = cpuPut (cpuAdvance cs3 4) 1#5 (cs3.pc + (hi3 +++ 0#12).signExtend 64) := by
    rw [hcs4_val]; exact cpuStep_p4 cs3 hi3
  have hcs4_pc : cs4.pc = c1Base + BitVec.ofNat 64 12 := by
    rw [hcs4_def]; dsimp only [cpuPut, writeRegCpu, cpuAdvance]; rw [hcs3_pc, BitVec.add_assoc]; rfl
  have hcs4_ra : cs4.reg 1#5 = c1Base + 8#64 + (hi3.signExtend 64 <<< 12) := by
    rw [hcs4_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide), hcs3_pc, signExtend_auipc_shift hi3]
  have hcs4_sp : cs4.reg 2#5 = s.reg 2#5 - 16#64 := by
    rw [hcs4_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hcs3_sp]
  have hcs4_a0 : cs4.reg 10#5 = s.reg 10#5 + 48#64 := by
    rw [hcs4_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hcs3_a0]
  have hcs4_a1 : cs4.reg 11#5 = s.reg 11#5 := by
    rw [hcs4_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hcs3_a1]
  have hcs4_mem : cs4.mem = cs2.mem := by rw [hcs4_def]; exact hcs3_mem
  have ha4' : StateAgrees canRead m4 cs4 := hcs4_def.symm ▸ ha4
  -- Step c1.4: jalr ra, lo3(ra) -> enters c3Base at depth 1/2
  obtain ⟨cs5, hcs5_val⟩ : ∃ cs5, cs5 = cpuStep cs4 (pInst5 lo3) := ⟨_, rfl⟩
  have hcs5_eq : cs5 = _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.cpuStep cs4 (pInst5 lo3) := by rw [hcs5_val]; rfl
  have hTarget3 : cs4.reg 1#5 + lo3.signExtend 64 = c3Base := by rw [hcs4_ra]; exact hReach3
  have hTgt3_2 : (cs4.reg 1#5 + lo3.signExtend 64).toNat % 2 = 0 := by rw [hTarget3]; omega
  obtain ⟨m5, hm5, hb5, ha5⟩ := step_base_jalr m4 cs4 hb4 ha4' c1Base 22 (_root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.linkedByte hi3 lo3)
    12 (by omega) hWin1' hAlign1 (by decide)
    (fun _ => by rw [hcs4_pc]; exact hSpan1 12 4 (by decide))
    (fun _ => by rw [hcs4_pc]; exact hSpan1 12 2 (by decide))
    (fun _ => by rw [hcs4_pc, BitVec.add_assoc]; exact hSpan1 14 2 (by decide))
    (fun i hi => hcs4_mem ▸ hcs2_code1 i hi) hcs4_pc lo3
    (by simp [_root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.linkedByte, _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.jalrWord]; rfl)
    (by simp [_root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.linkedByte, _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.jalrWord]; rfl)
    (by simp [_root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.linkedByte, _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.jalrWord]; rfl)
    (by simp [_root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.linkedByte, _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.jalrWord]; rfl) hTgt3_2
  have hcs5_def : cs5 = { cpuPut cs4 1#5 (cpuAdvance cs4 4).pc with
      pc := Sail.BitVec.update (cs4.reg 1#5 + lo3.signExtend 64) 0 0#1 } := by
    rw [hcs5_val]; exact cpuStep_p5 cs4 lo3
  have ha5' : StateAgrees canRead m5 cs5 := by
    have heq : { cpuPut cs4 1#5 (cpuAdvance cs4 4).pc with pc := cs4.reg 1#5 + lo3.signExtend 64 } = cs5 := by
      rw [hcs5_def, sail_update_even _ hTgt3_2]
    exact heq ▸ ha5
  have hcs5_pc : cs5.pc = c3Base := by
    rw [hcs5_def]; dsimp only; rw [sail_update_even _ hTgt3_2, hTarget3]
  have hcs5_ra : cs5.reg 1#5 = c1Base + BitVec.ofNat 64 16 := by
    rw [hcs5_def, cpu_with_pc_reg, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide)]
    dsimp only [cpuAdvance]; rw [hcs4_pc, BitVec.add_assoc]; rfl
  have hcs5_sp : cs5.reg 2#5 = s.reg 2#5 - 16#64 := by
    rw [hcs5_def, cpu_with_pc_reg, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), hcs4_sp]
  have hcs5_a0 : cs5.reg 10#5 = s.reg 10#5 + 48#64 := by
    rw [hcs5_def, cpu_with_pc_reg, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), hcs4_a0]
  have hcs5_a1 : cs5.reg 11#5 = s.reg 11#5 := by
    rw [hcs5_def, cpu_with_pc_reg, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), hcs4_a1]
  have hcs5_mem : cs5.mem = cs2.mem := by
    rw [hcs5_def, hcs4_def, hcs3_def]; rfl
  have hcs5_ra_mem : read64Mem cs5.mem (s.reg 2#5 - 16#64) = raRet := by
    rw [hcs5_mem, hcs2_def]
    dsimp only [cpuAdvance]
    rw [hcs1_sp, hcs1_ra, hcs1_mem]
    exact read64Mem_memWrite64_self s.mem (s.reg 2#5 - 16#64) raRet hSpWin1.noWrap
  let evs1 : List Event :=
    [mkEvent s c1Inst0, mkEvent cs1 c1Inst1, mkEvent cs2 c1Inst2, mkEvent cs3 (pInst4 hi3), mkEvent cs4 (pInst5 lo3)]
  have hLiftC1_1 : ∀ mPost sPost evsPost,
      _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.SailDWalk canRead 1 m5 cs5 mPost sPost evsPost →
      _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.SailDWalk canRead 0 m s mPost sPost (evs1 ++ evsPost) := fun _ _ _ hPost =>
    _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.SailDWalk.step (by rfl) (by rfl) hm1 hcs1_eq ha1' (
      _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.SailDWalk.step (by rfl) (by rfl) hm2 hcs2_eq ha2' (
      _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.SailDWalk.step (by rfl) (by rfl) hm3 hcs3_eq ha3' (
      _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.SailDWalk.step (by rfl) (by rfl) hm4 hcs4_eq ha4' (
      _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.SailDWalk.call (by rfl) hm5 hcs5_eq ha5' hPost))))
  have hLiftPrev_1 : ∀ mPost sPost evsPost,
      SailDWalk canRead 2 m5 cs5 mPost sPost evsPost →
      SailDWalk canRead 1 m s mPost sPost (evs1 ++ evsPost) := fun _ _ _ hPost =>
    SailDWalk.step (by rfl) (by rfl) hm1 hcs1_val ha1' (
      SailDWalk.step (by rfl) (by rfl) hm2 hcs2_val ha2' (
      SailDWalk.step (by rfl) (by rfl) hm3 hcs3_val ha3' (
      SailDWalk.step (by rfl) (by rfl) hm4 hcs4_val ha4' (
      SailDWalk.call (by rfl) hm5 hcs5_val ha5' hPost))))
  have h1_len : evs1.length = 5 := rfl
  have h1_tgt : evs1.filterMap Event.target = [c3Base] := by
    dsimp only [evs1, mkEvent, targetAt, _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.targetAt,
      c1Inst0, c1Inst1, c1Inst2, pInst4, pInst5]
    simp only [List.filterMap_cons, List.filterMap_nil]
    rw [sail_update_even _ hTgt3_2, hTarget3]
  have h1_sp : ∀ ev ∈ evs1, ev.sp = s.reg 2#5 ∨ ev.sp = s.reg 2#5 - 16#64 := by
    intro ev hev
    simp only [evs1, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr hcs1_sp
    · exact Or.inr hcs2_sp
    · exact Or.inr hcs3_sp
    · exact Or.inr hcs4_sp
  have h1_rd : ((evs1.flatMap Event.accesses).filter fun da => da.write == false) = [] := by
    dsimp only [evs1, mkEvent, dataAccessesAt, _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.dataAccessesAt,
      _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.dataAccesses, c1Inst0, c1Inst1, c1Inst2, pInst4, pInst5]
    simp
  have h1_wr : ((evs1.flatMap Event.accesses).filter fun da => da.write == true) = [⟨true, s.reg 2#5 - 16#64, 8⟩] := by
    dsimp only [evs1, mkEvent, dataAccessesAt, _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.dataAccessesAt,
      _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.dataAccesses, c1Inst0, c1Inst1, c1Inst2, pInst4, pInst5]
    simp [hcs1_sp]
  exact ⟨m5, cs5, evs1, hLiftC1_1, hLiftPrev_1, hb5, ha5', hcs5_pc, hcs5_ra, hcs5_sp, hcs5_a0, hcs5_a1,
    (fun i hi => by rw [hcs5_mem]; exact hcs2_code1 i hi),
    (fun i hi => by rw [hcs5_mem]; exact hcs2_code3 i hi),
    hcs5_ra_mem, h1_len, h1_tgt, h1_sp, h1_rd, h1_wr⟩

set_option maxHeartbeats 1200000 in
private theorem c1_run_c3 {canRead : Addr → Nat → Bool}
    (m5 : SailMachine) (cs5 : CPU) (p : Preset)
    (c1Base c3Base sp0 a0_0 outAddr : Addr) (hi3 : BitVec 20) (lo3 : BitVec 12)
    (hb5 : ScalarBoard m5) (ha5' : StateAgrees canRead m5 cs5)
    (hWin1 : RAMWindow c1Base 24) (hAlign1 : c1Base.toNat % 4 = 0)
    (hWin3 : RAMWindow c3Base 12) (hAlign3 : c3Base.toNat % 4 = 0)
    (hCR3 : ∀ j < 12, canRead (c3Base + BitVec.ofNat 64 j) 1 = true)
    (hcs2_code1 : ∀ i < 22, cs5.mem (c1Base + BitVec.ofNat 64 i) = _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.linkedByte hi3 lo3 i)
    (hcs2_code3 : ∀ i < (_root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.presetBytes p).size,
      cs5.mem (c3Base + BitVec.ofNat 64 i) = (_root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.presetBytes p)[i]!.toBitVec)
    (hcs5_pc : cs5.pc = c3Base) (hcs5_ra : cs5.reg 1#5 = c1Base + BitVec.ofNat 64 16)
    (hcs5_sp : cs5.reg 2#5 = sp0 - 16#64) (hcs5_a0 : cs5.reg 10#5 = a0_0 + 48#64)
    (hcs5_a1 : cs5.reg 11#5 = outAddr)
    (hSlotWin : RAMWindow (a0_0 + 48#64) 8) (hSlotAlign : (a0_0 + 48#64).toNat % 8 = 0)
    (hSlotCR : canReadSpan canRead (a0_0 + 48#64) 8 = true)
    (hOutWin : RAMWindow outAddr 8) (hOutAlign : outAddr.toNat % 8 = 0)
    (hOutDisjCode : ∀ addr, Within outAddr.toNat 8 addr →
      ¬Within c1Base.toNat 24 addr ∧ ¬Within c3Base.toNat 10 addr) :
    ∃ m10 cs10 evs2,
      (∀ mPost sPost evsPost,
        _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.SailDWalk canRead 0 m10 cs10 mPost sPost evsPost →
        _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.SailDWalk canRead 1 m5 cs5 mPost sPost (evs2 ++ evsPost)) ∧
      (∀ mPost sPost evsPost,
        SailDWalk canRead 1 m10 cs10 mPost sPost evsPost →
        SailDWalk canRead 2 m5 cs5 mPost sPost (evs2 ++ evsPost)) ∧
      ScalarBoard m10 ∧ StateAgrees canRead m10 cs10 ∧
      cs10.pc = c1Base + BitVec.ofNat 64 16 ∧ cs10.reg 2#5 = sp0 - 16#64 ∧
      (∀ q, ¬Within outAddr.toNat 8 q → cs10.mem q = cs5.mem q) ∧
      (∀ i < 22, cs10.mem (c1Base + BitVec.ofNat 64 i) = _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.linkedByte hi3 lo3 i) ∧
      evs2.length = 5 ∧
      evs2.filterMap Event.target = [] ∧
      (∀ ev ∈ evs2, ev.sp = sp0 - 16#64) ∧
      ((evs2.flatMap Event.accesses).filter fun da => da.write == false) = [⟨false, a0_0 + 48#64, 8⟩] ∧
      ((evs2.flatMap Event.accesses).filter fun da => da.write == true) = [⟨true, outAddr, 8⟩] := by
  have hc3_sz : (_root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.presetBytes p).size = 10 := by cases p <;> rfl
  have hSp1 : ∀ i < 24, (c1Base + BitVec.ofNat 64 i).toNat = c1Base.toNat + i := fun i hi => by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have := hWin1.noWrap; unfold Fits at this; omega), Nat.mod_eq_of_lt (by have := hWin1.noWrap; unfold Fits at this; omega)]
  have hSp3 : ∀ i < 12, (c3Base + BitVec.ofNat 64 i).toNat = c3Base.toNat + i := fun i hi => by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have := hWin3.noWrap; unfold Fits at this; omega), Nat.mod_eq_of_lt (by have := hWin3.noWrap; unfold Fits at this; omega)]
  have hSpan3 : ∀ off lim, off + lim ≤ 12 →
      canReadSpan canRead (c3Base + BitVec.ofNat 64 off) lim = true := fun off lim hle =>
    span_from_base c3Base off 12 lim (by have := hWin3.noWrap; unfold Fits at this; omega) hCR3 hle
  -- Step c3.0: c.ld a2, 0(a0)
  let cs6 := cpuStep cs5 c3Inst0
  have hcs6_eq : cs6 = _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.cpuStep cs5 c3Inst0 := rfl
  have hWinL3 : RAMWindow (cs5.reg 10#5 + (0#12 : BitVec 12).signExtend 64) 8 := by
    rw [hcs5_a0, show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]; exact hSlotWin
  have hAlignL3 : (cs5.reg 10#5 + (0#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [hcs5_a0, show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]; exact hSlotAlign
  have hCanL3 : canReadSpan canRead (cs5.reg 10#5 + (0#12 : BitVec 12).signExtend 64) 8 = true := by
    rw [hcs5_a0, show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]; exact hSlotCR
  obtain ⟨m6, hm6, hb6, ha6⟩ := step_rvc_load8 m5 cs5 hb5 ha5' c3Base 10 (fun i => (_root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.presetBytes p)[i]!.toBitVec)
    0 (by omega) (BitVec.add_zero c3Base ▸ hWin3.offset (k := 0) (size := 10) (by omega)) hAlign3 (by decide)
    (by rw [hcs5_pc]; simpa [BitVec.add_zero] using hSpan3 0 2 (by decide))
    (fun _ => by rw [hcs5_pc]; simpa [BitVec.add_zero] using hSpan3 0 4 (by decide))
    (fun i hi => hcs2_code3 i (hc3_sz ▸ hi)) (by rw [hcs5_pc, BitVec.add_zero])
    0x6110#16 (by cases p <;> rfl) (by decide)
    c3Inst0 10#5 12#5 0#12 (dec_c3_0 m5 hb5)
    (by dsimp only [executeSupported, executeScalar, c3Inst0]; rfl)
    hWinL3 hAlignL3 hCanL3
  have hcs6_def : cs6 = _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.stepCPU c3Inst0 cs5 :=
    cpuStep_c3_0 cs5
  have ha6' : StateAgrees canRead m6 cs6 := by
    have heq : cpuPut (cpuAdvance cs5 2) 12#5 (read64Mem cs5.mem (cs5.reg 10#5 + (0#12 : BitVec 12).signExtend 64)) = cs6 := by
      rw [hcs6_def]; dsimp only [_root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.stepCPU, c3Inst0]
      rw [show _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.cregReg ⟨2#3⟩ = 10#5 from rfl,
        show _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.cregReg ⟨4#3⟩ = 12#5 from rfl,
        show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl,
        show zero_extend (m := 64) ((0#5 : BitVec 5) +++ 0b000#3) = 0#64 from rfl,
        BitVec.add_zero, c3_memRead64_eq]
      simp [_root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.cpuPut, cpuPut, writeRegCpu, cpuAdvance]
    exact heq ▸ ha6
  have hcs6_pc : cs6.pc = c3Base + BitVec.ofNat 64 2 := by
    rw [hcs6_def]; dsimp only [_root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.stepCPU, c3Inst0]; rw [hcs5_pc]
  have hcs6_ra : cs6.reg 1#5 = c1Base + BitVec.ofNat 64 16 := by
    rw [hcs6_def]; dsimp only [_root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.stepCPU, c3Inst0]
    rw [show _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.cregReg ⟨4#3⟩ = 12#5 from rfl,
      c3_cpuPut_eq_writeRegCpu, with_regs_reg, reg_writeRegCpu_other _ (by decide), hcs5_ra]
  have hcs6_sp : cs6.reg 2#5 = sp0 - 16#64 := by
    rw [hcs6_def]; dsimp only [_root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.stepCPU, c3Inst0]
    rw [show _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.cregReg ⟨4#3⟩ = 12#5 from rfl,
      c3_cpuPut_eq_writeRegCpu, with_regs_reg, reg_writeRegCpu_other _ (by decide), hcs5_sp]
  have hcs6_a1 : cs6.reg 11#5 = outAddr := by
    rw [hcs6_def]; dsimp only [_root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.stepCPU, c3Inst0]
    rw [show _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.cregReg ⟨4#3⟩ = 12#5 from rfl,
      c3_cpuPut_eq_writeRegCpu, with_regs_reg, reg_writeRegCpu_other _ (by decide), hcs5_a1]
  have hcs6_mem : cs6.mem = cs5.mem := rfl
  -- Step c3.1: c.srli a2, 5/3
  let cs7 := cpuStep cs6 (c3Inst1 p)
  have hcs7_eq : cs7 = _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.cpuStep cs6 (c3Inst1 p) := rfl
  let hw_c31 : BitVec 16 := if p = .mainnet then 0x8215#16 else 0x820d#16
  let sh_c31 : BitVec 6 := if p = .mainnet then 5#6 else 3#6
  obtain ⟨m7, hm7, hb7, ha7⟩ := step_rvc_gpr m6 cs6 hb6 ha6' c3Base 10 (fun i => (_root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.presetBytes p)[i]!.toBitVec)
    2 (by omega) (by simpa only [BitVec.add_zero] using hWin3.offset (k := 0) (size := 10) (by omega)) hAlign3 (by decide)
    (by rw [hcs6_pc]; exact hSpan3 2 2 (by decide))
    (fun h => by
      rw [hcs6_pc] at h
      have hf := is_aligned4_false_of_mod4_eq2
        (mod4_eq2_of_base hAlign3 (off := 2) (by have := hWin3.noWrap; unfold Fits at this; omega) (by decide))
      rw [h] at hf; cases hf)
    (fun i hi => hcs2_code3 i (hc3_sz ▸ hi)) hcs6_pc hw_c31 (by cases p <;> rfl)
    (by cases p <;> decide) (c3Inst1 p)
    (.Make_instruction_S (.SHIFTIOP (sh_c31, .Regidx 12#5, .Regidx 12#5, .SRLI)))
    12#5 (cs6.reg 12#5 >>> sh_c31.toNat)
    (by cases p; exact dec_c3_1_mainnet m6 hb6; exact dec_c3_1_minimal m6 hb6)
    (by cases p <;> dsimp only [executeSupported, executeScalar, c3Inst1, sh_c31] <;> rfl)
    (exec_SHIFTIOP (setNextPC m6 (cpuAdvance cs6 2).pc) cs6 (ha6'.regs.next _) sh_c31 12#5 12#5 .SRLI)
  have hcs7_def : cs7 = _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.stepCPU (c3Inst1 p) cs6 :=
    cpuStep_c3_1 cs6 p
  have ha7' : StateAgrees canRead m7 cs7 := by
    have heq : cpuPut (cpuAdvance cs6 2) 12#5 (cs6.reg 12#5 >>> sh_c31.toNat) = cs7 := by
      rw [hcs7_def]
      cases p <;> simp [_root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.stepCPU,
        show _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.cregReg ⟨4#3⟩ = 12#5 from rfl,
        _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.cpuPut, cpuPut, writeRegCpu, cpuAdvance, sh_c31]
    exact heq ▸ ha7
  have hcs7_pc : cs7.pc = c3Base + BitVec.ofNat 64 4 := by
    rw [hcs7_def]
    cases p <;> (dsimp only [c3Inst1, _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.stepCPU]; rw [hcs6_pc, BitVec.add_assoc]; rfl)
  have hcs7_ra : cs7.reg 1#5 = c1Base + BitVec.ofNat 64 16 := by
    rw [hcs7_def]
    cases p <;> ·
      dsimp only [c3Inst1, _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.stepCPU]
      rw [show _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.cregReg ⟨4#3⟩ = 12#5 from rfl,
        c3_cpuPut_eq_writeRegCpu, with_regs_reg, reg_writeRegCpu_other _ (by decide), hcs6_ra]
  have hcs7_sp : cs7.reg 2#5 = sp0 - 16#64 := by
    rw [hcs7_def]
    cases p <;> ·
      dsimp only [c3Inst1, _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.stepCPU]
      rw [show _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.cregReg ⟨4#3⟩ = 12#5 from rfl,
        c3_cpuPut_eq_writeRegCpu, with_regs_reg, reg_writeRegCpu_other _ (by decide), hcs6_sp]
  have hcs7_a1 : cs7.reg 11#5 = outAddr := by
    rw [hcs7_def]
    cases p <;> ·
      dsimp only [c3Inst1, _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.stepCPU]
      rw [show _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.cregReg ⟨4#3⟩ = 12#5 from rfl,
        c3_cpuPut_eq_writeRegCpu, with_regs_reg, reg_writeRegCpu_other _ (by decide), hcs6_a1]
  have hcs7_mem : cs7.mem = cs5.mem := by
    rw [hcs7_def]
    cases p <;> ·
      dsimp only [c3Inst1, _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.stepCPU]
      rw [show _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.cregReg ⟨4#3⟩ = 12#5 from rfl]
      simp only [_root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.cpuPut,
        eq_false (by decide : (12#5 : Reg) ≠ 0#5), ite_false]
      exact hcs6_mem
  -- Step c3.2: c.sd a2, 0(a1)
  let cs8 := cpuStep cs7 c3Inst2
  have hcs8_eq : cs8 = _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.cpuStep cs7 c3Inst2 := rfl
  have hWinS3 : RAMWindow (cs7.reg 11#5 + (0#12 : BitVec 12).signExtend 64) 8 := by
    rw [hcs7_a1, show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]; exact hOutWin
  have hAlignS3 : (cs7.reg 11#5 + (0#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [hcs7_a1, show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]; exact hOutAlign
  obtain ⟨m8, hm8, hb8, ha8⟩ := step_rvc_store8 m7 cs7 hb7 ha7' c3Base 10 (fun i => (_root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.presetBytes p)[i]!.toBitVec)
    4 (by omega) (by simpa only [BitVec.add_zero] using hWin3.offset (k := 0) (size := 10) (by omega)) hAlign3 (by decide)
    (by rw [hcs7_pc]; exact hSpan3 4 2 (by decide))
    (fun _ => by rw [hcs7_pc]; exact hSpan3 4 4 (by decide))
    (fun i hi => hcs7_mem ▸ hcs2_code3 i (hc3_sz ▸ hi)) hcs7_pc 0xe190#16 (by cases p <;> rfl) (by decide)
    c3Inst2 12#5 11#5 0#12 (dec_c3_2 m7 hb7)
    (by dsimp only [executeSupported, executeScalar, c3Inst2]; rfl) hWinS3 hAlignS3
  have ha8' : StateAgrees canRead m8 cs8 := by
    have hmw_eq : _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.memWrite64 cs7.mem (cs7.reg 11#5) (cs7.reg 12#5) =
        memWrite64 cs7.mem (cs7.reg 11#5) (cs7.reg 12#5) := by
      funext q
      have hfit : (cs7.reg 11#5).toNat + 8 ≤ 2 ^ 64 := by rw [hcs7_a1]; exact hOutWin.noWrap
      have hnat : ∀ k < 8, BitVec.ofNat 64 ((cs7.reg 11#5).toNat + k) = cs7.reg 11#5 + BitVec.ofNat 64 k := fun k hk => by
        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      simp only [_root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.memWrite64, _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.writeByteList, _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.storeBytes, _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.memWrite8,
        List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_succ,
        Nat.add_assoc, Nat.reduceAdd, List.foldl_cons, List.foldl_nil, Nat.add_zero,
        show BitVec.ofNat 64 (cs7.reg 11#5).toNat = cs7.reg 11#5 from by apply BitVec.eq_of_toNat_eq; simp,
        hnat 1 (by omega), hnat 2 (by omega), hnat 3 (by omega), hnat 4 (by omega),
        hnat 5 (by omega), hnat 6 (by omega), hnat 7 (by omega), memWrite64]
    have hcs8_def : cs8 = _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.stepCPU c3Inst2 cs7 :=
      cpuStep_c3_2 cs7
    have heq : { cpuAdvance cs7 2 with mem := memWrite64 cs7.mem (cs7.reg 11#5 + (0#12 : BitVec 12).signExtend 64) (cs7.reg 12#5) } = cs8 := by
      rw [hcs8_def]; dsimp only [_root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.stepCPU, c3Inst2]
      rw [show _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.cregReg ⟨3#3⟩ = 11#5 from rfl,
        show _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.cregReg ⟨4#3⟩ = 12#5 from rfl,
        show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl,
        show zero_extend (m := 64) ((0#5 : BitVec 5) +++ 0b000#3) = 0#64 from rfl,
        BitVec.add_zero, hmw_eq]; rfl
    exact heq ▸ ha8
  have hcs8_def : cs8 = _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.stepCPU c3Inst2 cs7 :=
    cpuStep_c3_2 cs7
  have hcs8_pc : cs8.pc = c3Base + BitVec.ofNat 64 6 := by
    rw [hcs8_def]; dsimp only [_root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.stepCPU, c3Inst2]; rw [hcs7_pc, BitVec.add_assoc]; rfl
  have hcs8_ra : cs8.reg 1#5 = c1Base + BitVec.ofNat 64 16 := by
    change cs8.regs 1#5 = c1Base + BitVec.ofNat 64 16; rw [hcs8_def]; exact hcs7_ra
  have hcs8_sp : cs8.reg 2#5 = sp0 - 16#64 := by
    change cs8.regs 2#5 = sp0 - 16#64; rw [hcs8_def]; exact hcs7_sp
  have hcs8_mem_out : ∀ q, ¬Within (outAddr).toNat 8 q → cs8.mem q = cs5.mem q := fun q hq => by
    rw [hcs8_def]; dsimp only [_root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.stepCPU, c3Inst2]
    rw [show _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.cregReg ⟨3#3⟩ = 11#5 from rfl, show zero_extend (m := 64) ((0#5 : BitVec 5) +++ 0b000#3) = 0#64 from rfl,
      BitVec.add_zero, hcs7_a1]
    have hfit : (outAddr).toNat + 8 ≤ 2 ^ 64 := hOutWin.noWrap
    have hnat : ∀ k < 8, BitVec.ofNat 64 ((outAddr).toNat + k) = outAddr + BitVec.ofNat 64 k := fun k hk => by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hne : ∀ k < 8, q ≠ outAddr + BitVec.ofNat 64 k := fun k hk heq =>
      hq (by unfold Within; rw [heq, BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega)
    have h0 := hne 0 (by omega); simp only [BitVec.add_zero] at h0
    simp [_root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.memWrite64, _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.writeByteList, _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.storeBytes, _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.memWrite8,
      List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_succ,
      Nat.add_assoc, Nat.reduceAdd, List.foldl_cons, List.foldl_nil, Nat.add_zero,
      show BitVec.ofNat 64 (outAddr).toNat = outAddr from by apply BitVec.eq_of_toNat_eq; simp,
      hnat 1 (by omega), hnat 2 (by omega), hnat 3 (by omega), hnat 4 (by omega),
      hnat 5 (by omega), hnat 6 (by omega), hnat 7 (by omega),
      h0, hne 1 (by omega), hne 2 (by omega), hne 3 (by omega), hne 4 (by omega),
      hne 5 (by omega), hne 6 (by omega), hne 7 (by omega), hcs7_mem]
  have hcs8_code1 : ∀ i < 22, cs8.mem (c1Base + BitVec.ofNat 64 i) = _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.linkedByte hi3 lo3 i := fun i hi => by
    rw [hcs8_mem_out _ (fun hw => (hOutDisjCode _ hw).1 (by unfold Within; rw [hSp1 i (by omega)]; omega))]; exact hcs2_code1 i hi
  have hcs8_code3 : ∀ i < (_root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.presetBytes p).size, cs8.mem (c3Base + BitVec.ofNat 64 i) = (_root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.presetBytes p)[i]!.toBitVec := fun i hi => by
    have hi10 : i < 10 := by rw [hc3_sz] at hi; exact hi
    rw [hcs8_mem_out _ (fun hw => (hOutDisjCode _ hw).2 (by unfold Within; rw [hSp3 i (by omega)]; omega))]; exact hcs2_code3 i hi
  -- Step c3.3: c.li a0, 0
  let cs9 := cpuStep cs8 c3Inst3
  have hcs9_eq : cs9 = _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.cpuStep cs8 c3Inst3 := rfl
  obtain ⟨m9, hm9, hb9, ha9⟩ := step_rvc_gpr m8 cs8 hb8 ha8' c3Base 10 (fun i => (_root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.presetBytes p)[i]!.toBitVec)
    6 (by omega) (by simpa only [BitVec.add_zero] using hWin3.offset (k := 0) (size := 10) (by omega)) hAlign3 (by decide)
    (by rw [hcs8_pc]; exact hSpan3 6 2 (by decide))
    (fun h => by
      rw [hcs8_pc] at h
      have hf := is_aligned4_false_of_mod4_eq2
        (mod4_eq2_of_base hAlign3 (off := 6) (by have := hWin3.noWrap; unfold Fits at this; omega) (by decide))
      rw [h] at hf; cases hf)
    (fun i hi => hcs8_code3 i (hc3_sz ▸ hi)) hcs8_pc 0x4501#16 (by cases p <;> rfl) (by decide)
    c3Inst3 (.Make_instruction_I (.ITYPE (0#12, .Regidx 0#5, .Regidx 10#5, .ADDI)))
    10#5 0#64 (dec_c3_3 m8 hb8)
    (by dsimp only [executeSupported, executeScalar, c3Inst3]; rfl)
    (by
      have he := exec_ITYPE (setNextPC m8 (cpuAdvance cs8 2).pc) cs8 (ha8'.regs.next _) 0#12 0#5 10#5 .ADDI
      dsimp only at he; rw [show cs8.reg 0#5 = 0#64 from by simp [CPU.reg], BitVec.zero_add] at he
      simpa only [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl] using he)
  have hcs9_def : cs9 = _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.stepCPU c3Inst3 cs8 :=
    cpuStep_c3_3 cs8
  have ha9' : StateAgrees canRead m9 cs9 := by
    have heq : cpuPut (cpuAdvance cs8 2) 10#5 0#64 = cs9 := by
      rw [hcs9_def]; dsimp only [_root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.stepCPU, c3Inst3]
      simp [_root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.cpuPut, cpuPut, writeRegCpu, cpuAdvance]
    exact heq ▸ ha9
  have hcs9_pc : cs9.pc = c3Base + BitVec.ofNat 64 8 := by
    rw [hcs9_def]; dsimp only [_root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.stepCPU, c3Inst3]; rw [hcs8_pc, BitVec.add_assoc]; rfl
  have hcs9_ra : cs9.reg 1#5 = c1Base + BitVec.ofNat 64 16 := by
    rw [hcs9_def]; dsimp only [_root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.stepCPU, c3Inst3]
    rw [c3_cpuPut_eq_writeRegCpu, with_regs_reg, reg_writeRegCpu_other _ (by decide), hcs8_ra]
  have hcs9_sp : cs9.reg 2#5 = sp0 - 16#64 := by
    rw [hcs9_def]; dsimp only [_root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.stepCPU, c3Inst3]
    rw [c3_cpuPut_eq_writeRegCpu, with_regs_reg, reg_writeRegCpu_other _ (by decide), hcs8_sp]
  have hcs9_mem : cs9.mem = cs8.mem := by rw [hcs9_def]; rfl
  -- Step c3.4: c.jr ra (returns from c3 to c1Base + 16)
  let cs10 := cpuStep cs9 pInst15
  have hcs10_eq : cs10 = _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.cpuStep cs9 pInst15 := rfl
  have hRa3_2 : (cs9.reg 1#5).toNat % 2 = 0 := by
    rw [hcs9_ra]; exact mod2_of_mod4_even hAlign1 (by have := hWin1.noWrap; unfold Fits at this; omega) (by decide)
  obtain ⟨m10, hm10, hb10, ha10⟩ := step_rvc_jr_win4 m9 cs9 hb9 ha9' c3Base 10 (fun i => (_root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.presetBytes p)[i]!.toBitVec)
    8 (by omega) (by simpa only [BitVec.add_zero] using hWin3.offset (k := 0) (size := 10) (by omega)) hAlign3 (by decide)
    (by rw [hcs9_pc]; exact hSpan3 8 2 (by decide))
    (fun _ => by rw [hcs9_pc]; exact hSpan3 8 4 (by decide))
    (fun i hi => hcs9_mem ▸ hcs8_code3 i (hc3_sz ▸ hi)) hcs9_pc (by cases p <;> rfl) hRa3_2
    (fun _ => by rw [hcs9_pc]; exact hWin3.offset (by omega))
  have hcs10_def : cs10 = { cs9 with pc := cs9.reg 1#5 } := cpuStep_p15 cs9
  have hcs10_pc : cs10.pc = c1Base + BitVec.ofNat 64 16 := by
    rw [hcs10_def]; exact hcs9_ra
  have hcs10_sp : cs10.reg 2#5 = sp0 - 16#64 := by
    change cs10.regs 2#5 = sp0 - 16#64; rw [hcs10_def]; exact hcs9_sp
  have hcs10_mem : cs10.mem = cs8.mem := by
    rw [hcs10_def]; exact hcs9_mem
  have hcs10_code1 : ∀ i < 22, cs10.mem (c1Base + BitVec.ofNat 64 i) = _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.linkedByte hi3 lo3 i := fun i hi => by
    rw [hcs10_mem]; exact hcs8_code1 i hi
  have hcs10_mem_out : ∀ q, ¬Within outAddr.toNat 8 q → cs10.mem q = cs5.mem q := fun q hq => by
    rw [hcs10_mem]; exact hcs8_mem_out q hq
  let evs2 : List Event :=
    [mkEvent cs5 c3Inst0, mkEvent cs6 (c3Inst1 p), mkEvent cs7 c3Inst2, mkEvent cs8 c3Inst3, mkEvent cs9 pInst15]
  have hLiftC1_2 : ∀ mPost sPost evsPost,
      _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.SailDWalk canRead 0 m10 cs10 mPost sPost evsPost →
      _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.SailDWalk canRead 1 m5 cs5 mPost sPost (evs2 ++ evsPost) := fun _ _ _ hPost =>
    _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.SailDWalk.step (by rfl) (by rfl) hm6 hcs6_eq ha6' (
      _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.SailDWalk.step (by cases p <;> rfl) (by cases p <;> rfl) hm7 hcs7_eq ha7' (
      _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.SailDWalk.step (by rfl) (by rfl) hm8 hcs8_eq ha8' (
      _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.SailDWalk.step (by rfl) (by rfl) hm9 hcs9_eq ha9' (
      _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.SailDWalk.ret (by rfl) hm10 hcs10_eq ha10 hPost))))
  have hLiftPrev_2 : ∀ mPost sPost evsPost,
      SailDWalk canRead 1 m10 cs10 mPost sPost evsPost →
      SailDWalk canRead 2 m5 cs5 mPost sPost (evs2 ++ evsPost) := fun _ _ _ hPost =>
    SailDWalk.step (by rfl) (by rfl) hm6 rfl ha6' (
      SailDWalk.step (by cases p <;> rfl) (by cases p <;> rfl) hm7 rfl ha7' (
      SailDWalk.step (by rfl) (by rfl) hm8 rfl ha8' (
      SailDWalk.step (by rfl) (by rfl) hm9 rfl ha9' (
      SailDWalk.ret (by rfl) hm10 rfl ha10 hPost))))
  have h2_len : evs2.length = 5 := rfl
  have h2_tgt : evs2.filterMap Event.target = [] := by
    dsimp only [evs2, mkEvent, targetAt, _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.targetAt,
      c3Inst0, c3Inst1, c3Inst2, c3Inst3, pInst15]
    cases p <;> simp
  have h2_sp : ∀ ev ∈ evs2, ev.sp = sp0 - 16#64 := by
    intro ev hev
    simp only [evs2, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl
    · exact hcs5_sp
    · exact hcs6_sp
    · exact hcs7_sp
    · exact hcs8_sp
    · exact hcs9_sp
  have h2_rd : ((evs2.flatMap Event.accesses).filter fun da => da.write == false) = [⟨false, a0_0 + 48#64, 8⟩] := by
    dsimp only [evs2, mkEvent, dataAccessesAt, _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.dataAccessesAt,
      _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.dataAccesses, c3Inst0, c3Inst1, c3Inst2, c3Inst3, pInst15]
    cases p <;> simp [show _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.cregReg ⟨2#3⟩ = 10#5 from rfl,
      show zero_extend (m := 64) 0#8 = 0#64 from rfl, BitVec.add_zero, hcs5_a0]
  have h2_wr : ((evs2.flatMap Event.accesses).filter fun da => da.write == true) = [⟨true, outAddr, 8⟩] := by
    dsimp only [evs2, mkEvent, dataAccessesAt, _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.dataAccessesAt,
      _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.dataAccesses, c3Inst0, c3Inst1, c3Inst2, c3Inst3, pInst15]
    cases p <;> simp [show _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.cregReg ⟨3#3⟩ = 11#5 from rfl,
      show zero_extend (m := 64) 0#8 = 0#64 from rfl, BitVec.add_zero, hcs7_a1]
  exact ⟨m10, cs10, evs2, hLiftC1_2, hLiftPrev_2, hb10, ha10, hcs10_pc, hcs10_sp,
    hcs10_mem_out, hcs10_code1, h2_len, h2_tgt, h2_sp, h2_rd, h2_wr⟩

set_option maxHeartbeats 1200000 in
private theorem c1_run {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (p : Preset)
    (c1Base c3Base : Addr) (hi3 : BitVec 20) (lo3 : BitVec 12) (raRet : Addr)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hWin1 : RAMWindow c1Base 24) (hAlign1 : c1Base.toNat % 4 = 0)
    (hCR1 : ∀ j < 24, canRead (c1Base + BitVec.ofNat 64 j) 1 = true)
    (hCode1 : ∀ i < _root_.Lantern.Models.RISCV64.lantern_get_current_epoch.bytes0.size, s.mem (c1Base + BitVec.ofNat 64 i) = _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.linkedByte hi3 lo3 i)
    (hWin3 : RAMWindow c3Base 12) (hAlign3 : c3Base.toNat % 4 = 0)
    (hCR3 : ∀ j < 12, canRead (c3Base + BitVec.ofNat 64 j) 1 = true)
    (hCode3 : ∀ i < (_root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.presetBytes p).size, s.mem (c3Base + BitVec.ofNat 64 i) = (_root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.presetBytes p)[i]!.toBitVec)
    (hReach3 : (c1Base + 8#64 + (hi3.signExtend 64 <<< 12)) + lo3.signExtend 64 = c3Base)
    (hPc : s.pc = c1Base) (hRa : s.reg 1#5 = raRet) (hRa2 : raRet.toNat % 2 = 0)
    (hSpWin1 : RAMWindow (s.reg 2#5 - 16#64) 8) (hSpAlign1 : (s.reg 2#5 - 16#64).toNat % 8 = 0)
    (hSpCR1 : canReadSpan canRead (s.reg 2#5 - 16#64) 8 = true)
    (hSpDisjCode : ∀ addr, Within (s.reg 2#5 - 16#64).toNat 8 addr →
      ¬Within c1Base.toNat 24 addr ∧ ¬Within c3Base.toNat 10 addr)
    (hSlotWin : RAMWindow (s.reg 10#5 + 48#64) 8) (hSlotAlign : (s.reg 10#5 + 48#64).toNat % 8 = 0)
    (hSlotCR : canReadSpan canRead (s.reg 10#5 + 48#64) 8 = true)
    (hOutWin : RAMWindow (s.reg 11#5) 8) (hOutAlign : (s.reg 11#5).toNat % 8 = 0)
    (_hOutCR : canReadSpan canRead (s.reg 11#5) 8 = true)
    (hOutDisjCode : ∀ addr, Within (s.reg 11#5).toNat 8 addr →
      ¬Within c1Base.toNat 24 addr ∧ ¬Within c3Base.toNat 10 addr)
    (hOutDisjSp : ∀ addr, Within (s.reg 11#5).toNat 8 addr → ¬Within (s.reg 2#5 - 16#64).toNat 8 addr) :
    ∃ fc1Sail fc1Cpu evsC1,
      _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.SailDWalk canRead 0 m s fc1Sail fc1Cpu evsC1 ∧
      (∀ mPost sPost evsPost,
        SailDWalk canRead 0 fc1Sail fc1Cpu mPost sPost evsPost →
        SailDWalk canRead 1 m s mPost sPost (evsC1 ++ evsPost)) ∧
      ScalarBoard fc1Sail ∧ StateAgrees canRead fc1Sail fc1Cpu ∧
      fc1Cpu.pc = raRet ∧ fc1Cpu.reg 2#5 = s.reg 2#5 ∧
      evsC1.length = 13 ∧
      evsC1.filterMap Event.target = [c3Base] ∧
      (∀ ev ∈ evsC1, ev.sp = s.reg 2#5 ∨ ev.sp = s.reg 2#5 - 16#64) ∧
      ((evsC1.flatMap Event.accesses).filter fun da => da.write == false) =
        [⟨false, s.reg 10#5 + 48#64, 8⟩, ⟨false, s.reg 2#5 - 16#64, 8⟩] ∧
      ((evsC1.flatMap Event.accesses).filter fun da => da.write == true) =
        [⟨true, s.reg 2#5 - 16#64, 8⟩, ⟨true, s.reg 11#5, 8⟩] := by
  have hAdd16 : (s.reg 2#5 - 16#64) + (0x10#6 : BitVec 6).signExtend 64 = s.reg 2#5 := by
    rw [show (0x10#6 : BitVec 6).signExtend 64 = 16#64 from by decide]; exact BitVec.sub_add_cancel _ _
  have hWin1' : RAMWindow c1Base 22 := by simpa [BitVec.add_zero] using hWin1.offset (k := 0) (size := 22) (by omega)
  have hSpan1 : ∀ off lim, off + lim ≤ 24 →
      canReadSpan canRead (c1Base + BitVec.ofNat 64 off) lim = true := fun off lim hle =>
    span_from_base c1Base off 24 lim (by have := hWin1.noWrap; unfold Fits at this; omega) hCR1 hle
  obtain ⟨m5, cs5, evs1, hLiftC1_1, hLiftPrev_1, hb5, ha5', hcs5_pc, hcs5_ra, hcs5_sp, hcs5_a0, hcs5_a1,
      hcs5_code1, hcs5_code3, hcs5_ra_mem, h1_len, h1_tgt, h1_sp, h1_rd, h1_wr⟩ :=
    c1_run_enter_c3 m s p c1Base c3Base hi3 lo3 raRet hBoard hAgree hWin1 hAlign1 hCR1 hCode1 hWin3 hAlign3 hCode3 hReach3
      hPc hRa hSpWin1 hSpAlign1 hSpDisjCode
  obtain ⟨m10, cs10, evs2, hLiftC1_2, hLiftPrev_2, hb10, ha10, hcs10_pc, hcs10_sp,
      hcs10_mem_out, hcs8_code1, h2_len, h2_tgt, h2_sp, h2_rd, h2_wr⟩ :=
    c1_run_c3 m5 cs5 p c1Base c3Base (s.reg 2#5) (s.reg 10#5) (s.reg 11#5) hi3 lo3 hb5 ha5' hWin1 hAlign1
      hWin3 hAlign3 hCR3 hcs5_code1 hcs5_code3 hcs5_pc hcs5_ra hcs5_sp hcs5_a0 hcs5_a1
      hSlotWin hSlotAlign hSlotCR hOutWin hOutAlign hOutDisjCode
  have hcs10_mem : cs10.mem = cs10.mem := rfl
  -- Step c1.5: c.ldsp ra, 0(sp)
  let cs11 := cpuStep cs10 c1Inst5
  have hcs11_eq : cs11 = _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.cpuStep cs10 c1Inst5 := by
    dsimp only [cs11, cpuStep, _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.cpuStep, c1Inst5]; rfl
  have hWinL1 : RAMWindow (cs10.reg 2#5 + (0#12 : BitVec 12).signExtend 64) 8 := by
    rw [hcs10_sp, show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]; exact hSpWin1
  have hAlignL1 : (cs10.reg 2#5 + (0#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [hcs10_sp, show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]; exact hSpAlign1
  have hCanL1 : canReadSpan canRead (cs10.reg 2#5 + (0#12 : BitVec 12).signExtend 64) 8 = true := by
    rw [hcs10_sp, show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]; exact hSpCR1
  obtain ⟨m11, hm11, hb11, ha11⟩ := step_rvc_load8 m10 cs10 hb10 ha10 c1Base 22 (_root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.linkedByte hi3 lo3)
    16 (by omega) hWin1' hAlign1 (by decide)
    (by rw [hcs10_pc]; exact hSpan1 16 2 (by decide))
    (fun _ => by rw [hcs10_pc]; exact hSpan1 16 4 (by decide))
    (fun i hi => hcs10_mem ▸ hcs8_code1 i hi) hcs10_pc 0x6082#16
    (by simp [_root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.linkedByte]; decide) (by decide)
    c1Inst5 2#5 1#5 0#12 (dec_c1_5 m10 hb10)
    (by dsimp only [executeSupported, executeScalar]; rfl) hWinL1 hAlignL1 hCanL1
  have hcs11_def : cs11 = cpuPut (cpuAdvance cs10 2) 1#5 (read64Mem cs10.mem (cs10.reg 2#5)) :=
    cpuStep_c1_5 cs10
  have ha11' : StateAgrees canRead m11 cs11 := by
    rw [hcs11_def]; simpa only [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero] using ha11
  have hcs11_pc : cs11.pc = c1Base + BitVec.ofNat 64 18 := by
    rw [hcs11_def]; dsimp only [cpuPut, writeRegCpu, cpuAdvance]; rw [hcs10_pc, BitVec.add_assoc]; rfl
  have hcs11_sp : cs11.reg 2#5 = s.reg 2#5 - 16#64 := by
    rw [hcs11_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hcs10_sp]
  have hcs11_ra : cs11.reg 1#5 = raRet := by
    rw [hcs11_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide)]
    have hsp_eq : ∀ q, Within (s.reg 2#5 - 16#64).toNat 8 q → cs10.mem q = cs5.mem q := fun q hq =>
      hcs10_mem_out q (fun hw => hOutDisjSp q hw hq)
    have hr64 : read64Mem cs10.mem (s.reg 2#5 - 16#64) = read64Mem cs5.mem (s.reg 2#5 - 16#64) := by
      have hsub : ∀ j < 8, Within (s.reg 2#5 - 16#64).toNat 8 (s.reg 2#5 - 16#64 + BitVec.ofNat 64 j) := fun j hj => by
        unfold Within; have := hSpWin1.noWrap
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      have h0 := hsp_eq _ (hsub 0 (by omega)); simp only [BitVec.add_zero] at h0
      simp only [read64Mem, h0, hsp_eq _ (hsub 1 (by omega)), hsp_eq _ (hsub 2 (by omega)),
        hsp_eq _ (hsub 3 (by omega)), hsp_eq _ (hsub 4 (by omega)), hsp_eq _ (hsub 5 (by omega)),
        hsp_eq _ (hsub 6 (by omega)), hsp_eq _ (hsub 7 (by omega))]
    rw [hcs10_sp, hr64]; exact hcs5_ra_mem
  -- Step c1.6: c.addi sp, 16
  let cs12 := cpuStep cs11 c1Inst6
  have hcs12_eq : cs12 = _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.cpuStep cs11 c1Inst6 := rfl
  obtain ⟨m12, hm12, hb12, ha12⟩ := step_rvc_gpr m11 cs11 hb11 ha11' c1Base 22 (_root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.linkedByte hi3 lo3)
    18 (by omega) hWin1' hAlign1 (by decide)
    (by rw [hcs11_pc]; exact hSpan1 18 2 (by decide))
    (fun h => by
      rw [hcs11_pc] at h
      have hf := is_aligned4_false_of_mod4_eq2
        (mod4_eq2_of_base hAlign1 (off := 18) (by have := hWin1.noWrap; unfold Fits at this; omega) (by decide))
      rw [h] at hf; cases hf)
    (fun i hi => hcs10_mem ▸ hcs8_code1 i hi) hcs11_pc 0x0141#16
    (by simp [_root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.linkedByte]; decide) (by decide)
    c1Inst6 (.Make_instruction_I (.ITYPE ((0x10#6 : BitVec 6).signExtend 12, .Regidx 2#5, .Regidx 2#5, .ADDI)))
    2#5 (cs11.reg 2#5 + (0x10#6 : BitVec 6).signExtend 64)
    (dec_c1_6 m11 hb11) (by dsimp only [executeSupported, executeScalar]; rfl)
    (by
      have he := exec_ITYPE (setNextPC m11 (cpuAdvance cs11 2).pc) cs11 (ha11'.regs.next _)
        ((0x10#6 : BitVec 6).signExtend 12) 2#5 2#5 .ADDI
      dsimp only at he
      rw [show ((0x10#6 : BitVec 6).signExtend 12).signExtend 64 = (0x10#6 : BitVec 6).signExtend 64 from by decide] at he
      exact he)
  have hcs12_def : cs12 = cpuPut (cpuAdvance cs11 2) 2#5 (cs11.reg 2#5 + (0x10#6 : BitVec 6).signExtend 64) :=
    cpuStep_c1_6 cs11
  have hcs12_pc : cs12.pc = c1Base + BitVec.ofNat 64 20 := by
    rw [hcs12_def]; dsimp only [cpuPut, writeRegCpu, cpuAdvance]; rw [hcs11_pc, BitVec.add_assoc]; rfl
  have hcs12_sp : cs12.reg 2#5 = s.reg 2#5 := by
    rw [hcs12_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide), hcs11_sp, hAdd16]
  have hcs12_ra : cs12.reg 1#5 = raRet := by
    rw [hcs12_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hcs11_ra]
  have hcs12_mem : cs12.mem = cs10.mem := by rw [hcs12_def]; rfl
  -- Step c1.7: c.jr ra (returns from c1 to raRet)
  let cs13 := cpuStep cs12 pInst15
  have hcs13_eq : cs13 = _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.cpuStep cs12 pInst15 := rfl
  obtain ⟨m13, hm13, hb13, ha13⟩ := step_rvc_jr_win4 m12 cs12 hb12 ha12 c1Base 22 (_root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.linkedByte hi3 lo3)
    20 (by omega) hWin1' hAlign1 (by decide)
    (by rw [hcs12_pc]; exact hSpan1 20 2 (by decide))
    (fun _ => by rw [hcs12_pc]; exact hSpan1 20 4 (by decide))
    (fun i hi => hcs12_mem ▸ hcs10_mem ▸ hcs8_code1 i hi) hcs12_pc
    (by simp [_root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.linkedByte]; decide) (hcs12_ra ▸ hRa2)
    (fun _ => by rw [hcs12_pc]; exact hWin1.offset (by omega))
  have hcs13_def : cs13 = { cs12 with pc := cs12.reg 1#5 } := cpuStep_p15 cs12
  have hcs13_pc : cs13.pc = raRet := by rw [hcs13_def]; exact hcs12_ra
  have hcs13_sp : cs13.reg 2#5 = s.reg 2#5 := by
    change cs13.regs 2#5 = s.reg 2#5; rw [hcs13_def]; exact hcs12_sp
  let evs3 : List Event := [mkEvent cs10 c1Inst5, mkEvent cs11 c1Inst6, mkEvent cs12 pInst15]
  let evsC1 : List Event := evs1 ++ (evs2 ++ evs3)
  have hWalkC1 : _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.SailDWalk canRead 0 m s m13 cs13 evsC1 :=
    hLiftC1_1 m13 cs13 (evs2 ++ evs3) (hLiftC1_2 m13 cs13 evs3 (
      _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.SailDWalk.step (by rfl) (by rfl) hm11 hcs11_eq ha11' (
        _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.SailDWalk.step (by rfl) (by rfl) hm12 hcs12_eq ha12 (
        _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.SailDWalk.done (by rfl) hm13 hcs13_eq ha13))))
  have hLift : ∀ mPost sPost evsPost,
      SailDWalk canRead 0 m13 cs13 mPost sPost evsPost →
      SailDWalk canRead 1 m s mPost sPost (evsC1 ++ evsPost) := fun mPost sPost evsPost hPost => by
    dsimp only [evsC1]
    rw [List.append_assoc, List.append_assoc]
    exact hLiftPrev_1 mPost sPost (evs2 ++ (evs3 ++ evsPost)) (hLiftPrev_2 mPost sPost (evs3 ++ evsPost) (
      SailDWalk.step (by rfl) (by rfl) hm11 rfl ha11' (
        SailDWalk.step (by rfl) (by rfl) hm12 rfl ha12 (
        SailDWalk.ret (by rfl) hm13 rfl ha13 hPost))))
  have hC1_len : evsC1.length = 13 := by
    dsimp only [evsC1, evs3]; simp [h1_len, h2_len]
  have hC1_tgt : evsC1.filterMap Event.target = [c3Base] := by
    have h3_tgt : evs3.filterMap Event.target = [] := by
      dsimp only [evs3, mkEvent, targetAt, _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.targetAt, c1Inst5, c1Inst6, pInst15]
      simp
    dsimp only [evsC1]
    simp only [List.filterMap_append, h1_tgt, h2_tgt, h3_tgt, List.append_nil]
  have hC1_sp : ∀ ev ∈ evsC1, ev.sp = s.reg 2#5 ∨ ev.sp = s.reg 2#5 - 16#64 := by
    intro ev hev
    simp only [evsC1, List.mem_append] at hev
    rcases hev with h1 | h2 | h3
    · exact h1_sp ev h1
    · exact Or.inr (h2_sp ev h2)
    · simp only [evs3, List.mem_cons, List.not_mem_nil, or_false] at h3
      rcases h3 with rfl | rfl | rfl
      · exact Or.inr hcs10_sp
      · exact Or.inr hcs11_sp
      · exact Or.inl hcs12_sp
  have hC1_rd : ((evsC1.flatMap Event.accesses).filter fun da => da.write == false) =
      [⟨false, s.reg 10#5 + 48#64, 8⟩, ⟨false, s.reg 2#5 - 16#64, 8⟩] := by
    have h3_rd : ((evs3.flatMap Event.accesses).filter fun da => da.write == false) =
        [⟨false, s.reg 2#5 - 16#64, 8⟩] := by
      dsimp only [evs3, mkEvent, dataAccessesAt, _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.dataAccessesAt,
        _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.dataAccesses, c1Inst5, c1Inst6, pInst15]
      simp [hcs10_sp]
    dsimp only [evsC1]
    simp only [List.flatMap_append, List.filter_append, h1_rd, h2_rd, h3_rd, List.nil_append, List.cons_append]
  have hC1_wr : ((evsC1.flatMap Event.accesses).filter fun da => da.write == true) =
      [⟨true, s.reg 2#5 - 16#64, 8⟩, ⟨true, s.reg 11#5, 8⟩] := by
    have h3_wr : ((evs3.flatMap Event.accesses).filter fun da => da.write == true) = [] := by
      dsimp only [evs3, mkEvent, dataAccessesAt, _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.dataAccessesAt,
        _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.dataAccesses, c1Inst5, c1Inst6, pInst15]
      simp
    dsimp only [evsC1]
    simp only [List.flatMap_append, List.filter_append, h1_wr, h2_wr, h3_wr, List.append_nil, List.nil_append, List.cons_append]
  exact ⟨m13, cs13, evsC1, hWalkC1, hLift, hb13, ha13, hcs13_pc, hcs13_sp,
    hC1_len, hC1_tgt, hC1_sp, hC1_rd, hC1_wr⟩

/-! ## Callee 2 Bridge & Execution (`c2_run`) -/

private theorem to_c2_board {m : SailMachine} (b : ScalarBoard m) : _root_.Lantern.RISCV64.lantern_saturating_sub.ScalarBoard m :=
  ⟨b.misa, b.privilege, b.status, b.security, b.pmpConfig, b.pmpAddresses, b.htif, b.pma⟩

private theorem c2_readGpr_eq (m : SailMachine) (r : Reg) :
    _root_.Lantern.RISCV64.lantern_saturating_sub.readGpr m r = Helpers.readGpr m r := by
  have hlt : r.toNat < 32 := r.isLt
  rcases (by omega :
    r.toNat = 0 ∨ r.toNat = 1 ∨ r.toNat = 2 ∨ r.toNat = 3 ∨
    r.toNat = 4 ∨ r.toNat = 5 ∨ r.toNat = 6 ∨ r.toNat = 7 ∨
    r.toNat = 8 ∨ r.toNat = 9 ∨ r.toNat = 10 ∨ r.toNat = 11 ∨
    r.toNat = 12 ∨ r.toNat = 13 ∨ r.toNat = 14 ∨ r.toNat = 15 ∨
    r.toNat = 16 ∨ r.toNat = 17 ∨ r.toNat = 18 ∨ r.toNat = 19 ∨
    r.toNat = 20 ∨ r.toNat = 21 ∨ r.toNat = 22 ∨ r.toNat = 23 ∨
    r.toNat = 24 ∨ r.toNat = 25 ∨ r.toNat = 26 ∨ r.toNat = 27 ∨
    r.toNat = 28 ∨ r.toNat = 29 ∨ r.toNat = 30 ∨ r.toNat = 31) with
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
  · have heq : r = BitVec.ofNat 5 r.toNat := BitVec.eq_of_toNat_eq (by simp)
    rw [heq, h]; rfl

private theorem to_c2_agree {canRead : Addr → Nat → Bool} {m : SailMachine} {s : CPU}
    (h : StateAgrees canRead m s) : _root_.Lantern.RISCV64.lantern_saturating_sub.StateAgrees m s canRead :=
  ⟨⟨h.regs.pc, fun r => (c2_readGpr_eq m r).trans (h.regs.gprs r)⟩, h.ram⟩

private theorem of_c2_board {m : SailMachine} (b : _root_.Lantern.RISCV64.lantern_saturating_sub.ScalarBoard m) : ScalarBoard m :=
  ⟨b.misa, b.privilege, b.status, b.security, b.pmpConfig, b.pmpAddresses, b.htif, b.pma⟩

private theorem of_c2_agree {canRead : Addr → Nat → Bool} {m : SailMachine} {s : CPU}
    (h : _root_.Lantern.RISCV64.lantern_saturating_sub.StateAgrees m s canRead) : StateAgrees canRead m s :=
  ⟨⟨h.regs.pc, fun r => (c2_readGpr_eq m r).symm.trans (h.regs.gprs r)⟩, h.ram⟩

set_option maxHeartbeats 1000000 in
private theorem c2_run {canRead canWrite : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU)
    (c2Base raRet : Addr)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hWin2 : RAMWindow c2Base 20) (hAlign2 : c2Base.toNat % 4 = 0)
    (hCR2 : ∀ j < 20, canRead (c2Base + BitVec.ofNat 64 j) 1 = true)
    (hCW2 : ∀ q, Within c2Base.toNat 20 q → canWrite q 1 = false)
    (hCode2 : ∀ i < 20, s.mem (c2Base + BitVec.ofNat 64 i) = _root_.Lantern.RISCV64.lantern_saturating_sub.linkedByte i)
    (hPc : s.pc = c2Base) (hRa : s.reg 1#5 = raRet) (hRa2 : raRet.toNat % 2 = 0)
    (hNotInC2 : ¬Within c2Base.toNat 20 raRet)
    (hAWin : RAMWindow (s.reg 10#5) 8) (hAAlign : (s.reg 10#5).toNat % 8 = 0)
    (hACR : canReadSpan canRead (s.reg 10#5) 8 = true)
    (hBWin : RAMWindow (s.reg 11#5) 8) (hBAlign : (s.reg 11#5).toNat % 8 = 0)
    (hBCR : canReadSpan canRead (s.reg 11#5) 8 = true)
    (hOutWin : RAMWindow (s.reg 12#5) 8) (hOutAlign : (s.reg 12#5).toNat % 8 = 0)
    (hOutPerm : ∀ j < 8, canRead (s.reg 12#5 + BitVec.ofNat 64 j) 1 = true ∧
      canWrite (s.reg 12#5 + BitVec.ofNat 64 j) 1 = true) :
    ∃ fc2Sail fc2Cpu evsC2,
      _root_.Lantern.RISCV64.lantern_saturating_sub.SailExec c2Base raRet canRead canWrite m s fc2Sail fc2Cpu evsC2 ∧
      (∀ mPost sPost evsPost,
        SailDWalk canRead 0 fc2Sail fc2Cpu mPost sPost evsPost →
        SailDWalk canRead 1 m s mPost sPost (evsC2 ++ evsPost)) ∧
      evsC2.length = (if u64At s.mem (s.reg 11#5).toNat < u64At s.mem (s.reg 10#5).toNat then 8 else 7) ∧
      evsC2.filterMap Event.target = [] ∧
      (∀ ev ∈ evsC2, ev.sp = s.reg 2#5) ∧
      ((evsC2.flatMap Event.accesses).filter fun da => da.write == false) =
        [⟨false, s.reg 10#5, 8⟩, ⟨false, s.reg 11#5, 8⟩] ∧
      ((evsC2.flatMap Event.accesses).filter fun da => da.write == true) =
        [⟨true, s.reg 12#5, 8⟩] ∧
      ScalarBoard fc2Sail ∧ StateAgrees canRead fc2Sail fc2Cpu ∧
      fc2Cpu.pc = raRet ∧ fc2Cpu.reg 2#5 = s.reg 2#5 := by
  have hSpan2 : ∀ off lim, off + lim ≤ 20 →
      canReadSpan canRead (c2Base + BitVec.ofNat 64 off) lim = true := fun off lim hle =>
    span_from_base c2Base off 20 lim (by have := hWin2.noWrap; unfold Fits at this; omega) hCR2 hle
  have hWithin_c2 : ∀ off, off < 20 → Within c2Base.toNat 20 (c2Base + BitVec.ofNat 64 off) := fun off hoff => by
    unfold Within; have := hWin2.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hNeRa_c2 : ∀ off, off < 20 → c2Base + BitVec.ofNat 64 off ≠ raRet := fun off hoff heq =>
    hNotInC2 (heq ▸ hWithin_c2 off hoff)
  have hCR_of_span : ∀ (a : Addr), canReadSpan canRead a 8 = true →
      ∀ i < 8, canRead (a + BitVec.ofNat 64 i) 1 = true := fun a hsp i hi => by
    have h0 := (Bool.and_eq_true _ _).mp hsp
    have h1 := (Bool.and_eq_true _ _).mp h0.2
    have h2 := (Bool.and_eq_true _ _).mp h1.2
    have h3 := (Bool.and_eq_true _ _).mp h2.2
    have h4 := (Bool.and_eq_true _ _).mp h3.2
    have h5 := (Bool.and_eq_true _ _).mp h4.2
    have h6 := (Bool.and_eq_true _ _).mp h5.2
    have h7 := (Bool.and_eq_true _ _).mp h6.2
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simpa [BitVec.add_zero] using h0.1
    · exact h1.1
    · simpa [BitVec.add_assoc] using h2.1
    · simpa [BitVec.add_assoc] using h3.1
    · simpa [BitVec.add_assoc] using h4.1
    · simpa [BitVec.add_assoc] using h5.1
    · simpa [BitVec.add_assoc] using h6.1
    · simpa [BitVec.add_assoc] using h7.1
  -- Step c2.0: c.ld a3, 0(a0)
  let s1 := cpuStep s c2Inst0
  obtain ⟨m1, hm1, hb1, ha1⟩ := step_rvc_load8 m s hBoard hAgree c2Base 20 _root_.Lantern.RISCV64.lantern_saturating_sub.linkedByte
    0 (by omega) hWin2 hAlign2 (by decide)
    (by rw [hPc]; simpa [BitVec.add_zero] using hSpan2 0 2 (by decide))
    (fun _ => by rw [hPc]; simpa [BitVec.add_zero] using hSpan2 0 4 (by decide))
    hCode2 (by rw [hPc, BitVec.add_zero]) 0x6114#16
    (by rw [_root_.Lantern.RISCV64.lantern_saturating_sub.linkedByte_val_1, _root_.Lantern.RISCV64.lantern_saturating_sub.linkedByte_val_0]; rfl) (by decide)
    c2Inst0 10#5 13#5 0#12 (dec_c2_0 m hBoard)
    (by dsimp only [executeSupported, executeScalar, c2Inst0, _root_.Lantern.RISCV64.lantern_saturating_sub.i0]; rfl)
    (by rw [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]; exact hAWin)
    (by rw [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]; exact hAAlign)
    (by rw [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]; exact hACR)
  have hs1_def : s1 = cpuPut (cpuAdvance s 2) 13#5 (read64Mem s.mem (s.reg 10#5)) := rfl
  have ha1' : StateAgrees canRead m1 s1 := by
    rw [hs1_def]; simpa only [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero] using ha1
  have hs1_pc : s1.pc = c2Base + BitVec.ofNat 64 2 := by
    rw [hs1_def]; dsimp only [cpuPut, cpuAdvance]; rw [hPc]; rfl
  have hs1_sp : s1.reg 2#5 = s.reg 2#5 := rfl
  have hs1_ra : s1.reg 1#5 = raRet := by change s.reg 1#5 = raRet; exact hRa
  have hs1_a1 : s1.reg 11#5 = s.reg 11#5 := rfl
  have hs1_a2 : s1.reg 12#5 = s.reg 12#5 := rfl
  have hs1_mem : s1.mem = s.mem := rfl
  -- Step c2.1: c.ld a4, 0(a1)
  let s2 := cpuStep s1 c2Inst1
  obtain ⟨m2, hm2, hb2, ha2⟩ := step_rvc_load8 m1 s1 hb1 ha1' c2Base 20 _root_.Lantern.RISCV64.lantern_saturating_sub.linkedByte
    2 (by omega) hWin2 hAlign2 (by decide)
    (by rw [hs1_pc]; exact hSpan2 2 2 (by decide))
    (fun h => by
      rw [hs1_pc] at h
      have hf := is_aligned4_false_of_mod4_eq2
        (mod4_eq2_of_base hAlign2 (off := 2) (by have := hWin2.noWrap; unfold Fits at this; omega) (by decide))
      rw [h] at hf; cases hf)
    (fun i hi => hs1_mem ▸ hCode2 i hi) hs1_pc 0x6198#16
    (by rw [_root_.Lantern.RISCV64.lantern_saturating_sub.linkedByte_val_3, _root_.Lantern.RISCV64.lantern_saturating_sub.linkedByte_val_2]; rfl) (by decide)
    c2Inst1 11#5 14#5 0#12 (dec_c2_1 m1 hb1)
    (by dsimp only [executeSupported, executeScalar, c2Inst1, _root_.Lantern.RISCV64.lantern_saturating_sub.i1]; rfl)
    (by rw [hs1_a1, show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]; exact hBWin)
    (by rw [hs1_a1, show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]; exact hBAlign)
    (by rw [hs1_a1, show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]; exact hBCR)
  have hs2_def : s2 = cpuPut (cpuAdvance s1 2) 14#5 (read64Mem s1.mem (s1.reg 11#5)) := rfl
  have ha2' : StateAgrees canRead m2 s2 := by
    rw [hs2_def]; simpa only [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero] using ha2
  have hs2_pc : s2.pc = c2Base + BitVec.ofNat 64 4 := by
    rw [hs2_def]; dsimp only [cpuPut, cpuAdvance]; rw [hs1_pc, BitVec.add_assoc]; rfl
  have hs2_sp : s2.reg 2#5 = s.reg 2#5 := hs1_sp
  have hs2_ra : s2.reg 1#5 = raRet := hs1_ra
  have hs2_a2 : s2.reg 12#5 = s.reg 12#5 := hs1_a2
  have hs2_a3 : s2.reg 13#5 = s1.reg 13#5 := rfl
  have hs2_mem : s2.mem = s.mem := rfl
  -- Step c2.2: c.li a5, 0
  let s3 := cpuStep s2 c2Inst2
  obtain ⟨m3, hm3, hb3, ha3⟩ := step_rvc_gpr m2 s2 hb2 ha2' c2Base 20 _root_.Lantern.RISCV64.lantern_saturating_sub.linkedByte
    4 (by omega) hWin2 hAlign2 (by decide)
    (by rw [hs2_pc]; exact hSpan2 4 2 (by decide))
    (fun _ => by rw [hs2_pc]; exact hSpan2 4 4 (by decide))
    (fun i hi => hs2_mem ▸ hCode2 i hi) hs2_pc 0x4781#16
    (by rw [_root_.Lantern.RISCV64.lantern_saturating_sub.linkedByte_val_5, _root_.Lantern.RISCV64.lantern_saturating_sub.linkedByte_val_4]; rfl) (by decide)
    c2Inst2 (.Make_instruction_I (.ITYPE (0#12, .Regidx 0#5, .Regidx 15#5, .ADDI)))
    15#5 0#64 (dec_c2_2 m2 hb2)
    (by dsimp only [executeSupported, executeScalar, c2Inst2, _root_.Lantern.RISCV64.lantern_saturating_sub.i2]; rfl)
    (by
      have he := exec_ITYPE (setNextPC m2 (cpuAdvance s2 2).pc) s2 (ha2'.regs.next _) 0#12 0#5 15#5 .ADDI
      dsimp only at he; rw [show s2.reg 0#5 = 0#64 from by simp [CPU.reg], BitVec.zero_add] at he
      simpa only [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl] using he)
  have hs3_def : s3 = cpuPut (cpuAdvance s2 2) 15#5 0#64 := rfl
  have hs3_pc : s3.pc = c2Base + BitVec.ofNat 64 6 := by
    rw [hs3_def]; dsimp only [cpuPut, cpuAdvance]; rw [hs2_pc, BitVec.add_assoc]; rfl
  have hs3_sp : s3.reg 2#5 = s.reg 2#5 := hs2_sp
  have hs3_ra : s3.reg 1#5 = raRet := hs2_ra
  have hs3_a2 : s3.reg 12#5 = s.reg 12#5 := hs2_a2
  have hs3_a3 : s3.reg 13#5 = s2.reg 13#5 := rfl
  have hs3_a4 : s3.reg 14#5 = s2.reg 14#5 := rfl
  have hs3_a5 : s3.reg 15#5 = 0#64 := rfl
  have hs3_mem : s3.mem = s.mem := rfl
  -- Step c2.3: bgeu a4, a3, +8
  let s4 := cpuStep s3 c2Inst3
  have hm2_3 : s3.pc.toNat % 2 = 0 := by rw [hs3_pc]; exact mod2_of_mod4_even hAlign2 (by have := hWin2.noWrap; unfold Fits at this; omega) (by decide)
  have hWin4_3 : RAMWindow s3.pc 4 := by rw [hs3_pc]; exact hWin2.offset (by omega)
  have hread4_3 : readValue s3.mem s3.pc 4 = 0x00d77463#32 := by
    rw [hs3_pc, read32_of_mem s3 c2Base 20 _root_.Lantern.RISCV64.lantern_saturating_sub.linkedByte 6 (by omega) (fun i hi => hs3_mem ▸ hCode2 i hi),
      _root_.Lantern.RISCV64.lantern_saturating_sub.linkedByte_val_6, _root_.Lantern.RISCV64.lantern_saturating_sub.linkedByte_val_7, _root_.Lantern.RISCV64.lantern_saturating_sub.linkedByte_val_8, _root_.Lantern.RISCV64.lantern_saturating_sub.linkedByte_val_9]; rfl
  have hread2_3 : readValue s3.mem s3.pc 2 = 0x7463#16 := by
    rw [hs3_pc, read16_of_mem s3 c2Base 20 _root_.Lantern.RISCV64.lantern_saturating_sub.linkedByte 6 (by omega) (fun i hi => hs3_mem ▸ hCode2 i hi),
      _root_.Lantern.RISCV64.lantern_saturating_sub.linkedByte_val_6, _root_.Lantern.RISCV64.lantern_saturating_sub.linkedByte_val_7]; rfl
  have hrvc_3 : isRVC (readValue s3.mem s3.pc 2) = false := by rw [hread2_3]; decide
  have hexec_3 := run_BTYPE_BGEU (setNextPC m3 (cpuAdvance s3 4).pc) s3 (ha3.regs.next _)
    (hb3.of_system (SystemRegistersAgree.setNextPC m3 _)) 14#5 13#5 8#13 (by decide) hm2_3
  have hexec_3' : (executeSupported c2Inst3).run (setNextPC m3 (cpuAdvance s3 4).pc) =
      .ok (.Retire_Success ())
        (if decide ((s3.reg 13#5).toNat ≤ (s3.reg 14#5).toNat) then
          setNextPC (setNextPC m3 (cpuAdvance s3 4).pc) (s3.pc + 8#64)
         else setNextPC m3 (cpuAdvance s3 4).pc) := by
    simpa only [c2Inst3, _root_.Lantern.RISCV64.lantern_saturating_sub.i3,
      show (8#13 : BitVec 13).signExtend 64 = 8#64 from rfl, decide_eq_true_eq] using hexec_3
  have hs4_def : s4 = (if !(s3.reg 14#5 < s3.reg 13#5) then { s3 with pc := s3.pc + 8#64 } else cpuAdvance s3 4) := rfl
  obtain ⟨m4, hret4, hb4, ha4⟩ := retire_branch m3 s3 ha3 hb3 4 c2Inst3
    (decide ((s3.reg 13#5).toNat ≤ (s3.reg 14#5).toNat)) (s3.pc + 8#64) hexec_3'
  have ha4' : StateAgrees canRead m4 s4 := by
    have heq : { s3 with pc := if decide ((s3.reg 13#5).toNat ≤ (s3.reg 14#5).toNat) = true
        then s3.pc + 8#64 else (cpuAdvance s3 4).pc } = s4 := by
      rw [hs4_def]
      by_cases h : s3.reg 14#5 < s3.reg 13#5
      · have hle : ¬((s3.reg 13#5).toNat ≤ (s3.reg 14#5).toNat) := by
          rw [BitVec.lt_def] at h; omega
        simp [h, hle, cpuAdvance]
      · have hle : (s3.reg 13#5).toNat ≤ (s3.reg 14#5).toNat := by
          rw [BitVec.lt_def] at h; omega
        simp [h, hle]
    exact heq ▸ ha4
  have hm4_step : stepScalar.run m3 = .ok (some c2Inst3) m4 :=
    stepScalar_base m3 m4 s3 ha3 hb3 hm2_3 hWin4_3
      (fun _ => by rw [hs3_pc]; exact hSpan2 6 4 (by decide))
      (fun _ => by rw [hs3_pc]; exact hSpan2 6 2 (by decide))
      (fun _ => by rw [hs3_pc, BitVec.add_assoc]; exact hSpan2 8 2 (by decide))
      0x00d77463#32 hread4_3 hrvc_3 c2Inst3 (dec_c2_3 m3 hb3) hret4
  have hs4_regs : s4.regs = s3.regs := by
    rw [hs4_def]; split <;> rfl
  have hs4_sp : s4.reg 2#5 = s.reg 2#5 := by
    change s4.regs 2#5 = s.reg 2#5; rw [hs4_regs]; exact hs3_sp
  have hs4_ra : s4.reg 1#5 = raRet := by
    change s4.regs 1#5 = raRet; rw [hs4_regs]; exact hs3_ra
  have hs4_a2 : s4.reg 12#5 = s.reg 12#5 := by
    change s4.regs 12#5 = s.reg 12#5; rw [hs4_regs]; exact hs3_a2
  have hs4_mem : s4.mem = s.mem := by
    rw [hs4_def]; by_cases h : s3.reg 14#5 < s3.reg 13#5 <;> simp [h, cpuAdvance, hs3_mem]
  -- Shared tail helper starting from pc = c2Base + 14#64 (`c2Inst5 -> c2Inst6 -> pInst15`)
  have c2_tail : ∀ (mT : SailMachine) (sT : CPU),
      ScalarBoard mT → StateAgrees canRead mT sT →
      sT.pc = c2Base + BitVec.ofNat 64 14 →
      sT.reg 1#5 = raRet → sT.reg 2#5 = s.reg 2#5 →
      sT.reg 12#5 = s.reg 12#5 →
      (∀ i < 20, sT.mem (c2Base + BitVec.ofNat 64 i) = _root_.Lantern.RISCV64.lantern_saturating_sub.linkedByte i) →
      ∃ mF sF evsT,
        _root_.Lantern.RISCV64.lantern_saturating_sub.SailExec c2Base raRet canRead canWrite mT sT mF sF evsT ∧
        (∀ mPost sPost evsPost,
          SailDWalk canRead 0 mF sF mPost sPost evsPost →
          SailDWalk canRead 1 mT sT mPost sPost (evsT ++ evsPost)) ∧
        evsT.length = 3 ∧
        evsT.filterMap Event.target = [] ∧
        (∀ ev ∈ evsT, ev.sp = s.reg 2#5) ∧
        ((evsT.flatMap Event.accesses).filter fun da => da.write == false) = [] ∧
        ((evsT.flatMap Event.accesses).filter fun da => da.write == true) = [⟨true, s.reg 12#5, 8⟩] ∧
        ScalarBoard mF ∧ StateAgrees canRead mF sF ∧
        sF.pc = raRet ∧ sF.reg 2#5 = s.reg 2#5 := by
    intro mT sT hbT haT hPcT hRaT hSpT hOutT hCodeT
    -- c2.5: c.sd a5, 0(a2)
    let st1 := cpuStep sT c2Inst5
    obtain ⟨mt1, hmt1, hbt1, hat1⟩ := step_rvc_store8 mT sT hbT haT c2Base 20 _root_.Lantern.RISCV64.lantern_saturating_sub.linkedByte
      14 (by omega) hWin2 hAlign2 (by decide)
      (by rw [hPcT]; exact hSpan2 14 2 (by decide))
      (fun h => by
        rw [hPcT] at h
        have hf := is_aligned4_false_of_mod4_eq2
          (mod4_eq2_of_base hAlign2 (off := 14) (by have := hWin2.noWrap; unfold Fits at this; omega) (by decide))
        rw [h] at hf; cases hf)
      hCodeT hPcT 0xe21c#16
      (by rw [_root_.Lantern.RISCV64.lantern_saturating_sub.linkedByte_val_15, _root_.Lantern.RISCV64.lantern_saturating_sub.linkedByte_val_14]; rfl) (by decide)
      c2Inst5 15#5 12#5 0#12 (dec_c2_5 mT hbT)
      (by dsimp only [executeSupported, executeScalar, c2Inst5, _root_.Lantern.RISCV64.lantern_saturating_sub.i5]; rfl)
      (by rw [hOutT, show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]; exact hOutWin)
      (by rw [hOutT, show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]; exact hOutAlign)
    have hst1_def : st1 = { cpuAdvance sT 2 with mem := memWrite64 sT.mem (sT.reg 12#5) (sT.reg 15#5) } := rfl
    have hat1' : StateAgrees canRead mt1 st1 := by
      rw [hst1_def]; simpa only [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero] using hat1
    have hst1_pc : st1.pc = c2Base + BitVec.ofNat 64 16 := by
      rw [hst1_def]; dsimp only [cpuAdvance]; rw [hPcT, BitVec.add_assoc]; rfl
    have hst1_sp : st1.reg 2#5 = s.reg 2#5 := hSpT
    have hst1_ra : st1.reg 1#5 = raRet := hRaT
    have hst1_out : ∀ q, ¬Within (s.reg 12#5).toNat 8 q → st1.mem q = sT.mem q := fun q hq => by
      rw [hst1_def]; dsimp only [cpuAdvance]; rw [hOutT]
      exact memWrite64_outside sT.mem (s.reg 12#5) (sT.reg 15#5) hOutWin.noWrap q hq
    have hst1_code : ∀ i < 20, st1.mem (c2Base + BitVec.ofNat 64 i) = _root_.Lantern.RISCV64.lantern_saturating_sub.linkedByte i := fun i hi => by
      have hnw : ¬Within (s.reg 12#5).toNat 8 (c2Base + BitVec.ofNat 64 i) := fun hw => by
        unfold Within at hw
        have hnat : (c2Base + BitVec.ofNat 64 i).toNat = c2Base.toNat + i := by
          have := hWin2.noWrap
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        let k := c2Base.toNat + i - (s.reg 12#5).toNat
        have hk : k < 8 := by omega
        have heq : c2Base + BitVec.ofNat 64 i = s.reg 12#5 + BitVec.ofNat 64 k := by
          apply BitVec.eq_of_toNat_eq; have := hOutWin.noWrap
          rw [hnat, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        have hcw := hCW2 _ (hWithin_c2 i hi)
        have hw1 := (hOutPerm k hk).2
        rw [← heq] at hw1; rw [hcw] at hw1; cases hw1
      rw [hst1_out _ hnw]; exact hCodeT i hi
    -- c2.6: c.li a0, 0
    let st2 := cpuStep st1 c2Inst6
    obtain ⟨mt2, hmt2, hbt2, hat2⟩ := step_rvc_gpr mt1 st1 hbt1 hat1' c2Base 20 _root_.Lantern.RISCV64.lantern_saturating_sub.linkedByte
      16 (by omega) hWin2 hAlign2 (by decide)
      (by rw [hst1_pc]; exact hSpan2 16 2 (by decide))
      (fun _ => by rw [hst1_pc]; exact hSpan2 16 4 (by decide))
      hst1_code hst1_pc 0x4501#16
      (by rw [_root_.Lantern.RISCV64.lantern_saturating_sub.linkedByte_val_17, _root_.Lantern.RISCV64.lantern_saturating_sub.linkedByte_val_16]; rfl) (by decide)
      c2Inst6 (.Make_instruction_I (.ITYPE (0#12, .Regidx 0#5, .Regidx 10#5, .ADDI)))
      10#5 0#64 (dec_c3_3 mt1 hbt1)
      (by dsimp only [executeSupported, executeScalar, c2Inst6, _root_.Lantern.RISCV64.lantern_saturating_sub.i6]; rfl)
      (by
        have he := exec_ITYPE (setNextPC mt1 (cpuAdvance st1 2).pc) st1 (hat1'.regs.next _) 0#12 0#5 10#5 .ADDI
        dsimp only at he; rw [show st1.reg 0#5 = 0#64 from by simp [CPU.reg], BitVec.zero_add] at he
        simpa only [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl] using he)
    have hst2_def : st2 = cpuPut (cpuAdvance st1 2) 10#5 0#64 := rfl
    have hst2_pc : st2.pc = c2Base + BitVec.ofNat 64 18 := by
      rw [hst2_def]; dsimp only [cpuPut, cpuAdvance]; rw [hst1_pc, BitVec.add_assoc]; rfl
    have hst2_sp : st2.reg 2#5 = s.reg 2#5 := hst1_sp
    have hst2_ra : st2.reg 1#5 = raRet := hst1_ra
    have hst2_mem : st2.mem = st1.mem := rfl
    -- c2.7: c.jr ra
    let st3 := cpuStep st2 pInst15
    obtain ⟨mt3, hmt3, hbt3, hat3⟩ := step_rvc_jr mt2 st2 hbt2 hat2 c2Base 20 _root_.Lantern.RISCV64.lantern_saturating_sub.linkedByte
      18 (by omega) hWin2 hAlign2 (by decide)
      (by rw [hst2_pc]; exact hSpan2 18 2 (by decide))
      (fun h => by
        rw [hst2_pc] at h
        have hf := is_aligned4_false_of_mod4_eq2
          (mod4_eq2_of_base hAlign2 (off := 18) (by have := hWin2.noWrap; unfold Fits at this; omega) (by decide))
        rw [h] at hf; cases hf)
      (fun i hi => hst2_mem ▸ hst1_code i hi) hst2_pc
      (by rw [_root_.Lantern.RISCV64.lantern_saturating_sub.linkedByte_val_19, _root_.Lantern.RISCV64.lantern_saturating_sub.linkedByte_val_18]; rfl) (hst2_ra ▸ hRa2)
    have hst3_pc : st3.pc = raRet := by change st2.reg 1#5 = raRet; exact hst2_ra
    have hst3_sp : st3.reg 2#5 = s.reg 2#5 := hst2_sp
    let evsT := [mkEvent sT c2Inst5, mkEvent st1 c2Inst6, mkEvent st2 pInst15]
    have hExecT : _root_.Lantern.RISCV64.lantern_saturating_sub.SailExec c2Base raRet canRead canWrite mT sT mt3 st3 evsT := by
      have hs5 : _root_.Lantern.RISCV64.lantern_saturating_sub.SailStep c2Base canRead canWrite mT sT mt1 st1 (mkEvent sT c2Inst5) := by
        refine _root_.Lantern.RISCV64.lantern_saturating_sub.SailStep.mk (to_c2_board hbT) (to_c2_agree haT) (hPcT ▸ hWithin_c2 14 (by omega))
          c2Inst5 hmt1 (to_c2_board hbt1) (to_c2_agree hat1') ?_ ?_ ?_
        · dsimp only [mkEvent, dataAccessesAt, targetAt, _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.targetAt, _root_.Lantern.RISCV64.lantern_saturating_sub.accessOf, c2Inst5, _root_.Lantern.RISCV64.lantern_saturating_sub.i5]
          simp [show _root_.Lantern.RISCV64.lantern_saturating_sub.cregReg ⟨4#3⟩ = 12#5 from rfl]
        · intro da hda
          dsimp only [_root_.Lantern.RISCV64.lantern_saturating_sub.accessOf, c2Inst5, _root_.Lantern.RISCV64.lantern_saturating_sub.i5] at hda
          simp only [show _root_.Lantern.RISCV64.lantern_saturating_sub.cregReg ⟨4#3⟩ = 12#5 from rfl, List.mem_singleton] at hda
          subst hda; dsimp only; simp only [ite_true, show (12 : Reg) = 12#5 from rfl, hOutT]; exact hOutPerm
        · intro q hnq; exact hst1_out q fun hw => by
            unfold Within at hw
            let j := q.toNat - (s.reg 12#5).toNat
            have hj : j < 8 := by omega
            have heq : q = s.reg 12#5 + BitVec.ofNat 64 j := by
              apply BitVec.eq_of_toNat_eq; have := hOutWin.noWrap
              rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
            exact hnq ⟨true, sT.reg 12#5, 8⟩ (by simp [_root_.Lantern.RISCV64.lantern_saturating_sub.accessOf, c2Inst5, _root_.Lantern.RISCV64.lantern_saturating_sub.i5, show _root_.Lantern.RISCV64.lantern_saturating_sub.cregReg ⟨4#3⟩ = 12#5 from rfl])
              rfl j hj (by rw [hOutT]; exact heq)
      have hs6 : _root_.Lantern.RISCV64.lantern_saturating_sub.SailStep c2Base canRead canWrite mt1 st1 mt2 st2 (mkEvent st1 c2Inst6) :=
        _root_.Lantern.RISCV64.lantern_saturating_sub.SailStep.mk (to_c2_board hbt1) (to_c2_agree hat1') (hst1_pc ▸ hWithin_c2 16 (by omega))
          c2Inst6 hmt2 (to_c2_board hbt2) (to_c2_agree hat2) rfl (fun _ h => by cases h) (fun _ _ => rfl)
      have hs7 : _root_.Lantern.RISCV64.lantern_saturating_sub.SailStep c2Base canRead canWrite mt2 st2 mt3 st3 (mkEvent st2 pInst15) :=
        _root_.Lantern.RISCV64.lantern_saturating_sub.SailStep.mk (to_c2_board hbt2) (to_c2_agree hat2) (hst2_pc ▸ hWithin_c2 18 (by omega))
          pInst15 hmt3 (to_c2_board hbt3) (to_c2_agree hat3) rfl (fun _ h => by cases h) (fun _ _ => rfl)
      exact _root_.Lantern.RISCV64.lantern_saturating_sub.SailExec.step (hPcT ▸ hNeRa_c2 14 (by omega)) hs5
        (_root_.Lantern.RISCV64.lantern_saturating_sub.SailExec.step (hst1_pc ▸ hNeRa_c2 16 (by omega)) hs6
          (_root_.Lantern.RISCV64.lantern_saturating_sub.SailExec.step (hst2_pc ▸ hNeRa_c2 18 (by omega)) hs7 (_root_.Lantern.RISCV64.lantern_saturating_sub.SailExec.done hst3_pc)))
    have hLiftT : ∀ mPost sPost evsPost,
        SailDWalk canRead 0 mt3 st3 mPost sPost evsPost →
        SailDWalk canRead 1 mT sT mPost sPost (evsT ++ evsPost) := fun mPost sPost evsPost hPost =>
      SailDWalk.step (by rfl) (by rfl) hmt1 rfl hat1' (
        SailDWalk.step (by rfl) (by rfl) hmt2 rfl hat2 (
        SailDWalk.ret (by rfl) hmt3 rfl hat3 hPost))
    have hT_tgt : evsT.filterMap Event.target = [] := by
      dsimp only [evsT, mkEvent, targetAt, _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.targetAt, c2Inst5, _root_.Lantern.RISCV64.lantern_saturating_sub.i5, c2Inst6, _root_.Lantern.RISCV64.lantern_saturating_sub.i6, pInst15]; rfl
    have hT_sp : ∀ ev ∈ evsT, ev.sp = s.reg 2#5 := by
      intro ev hev
      simp only [evsT, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl
      · exact hSpT
      · exact hst1_sp
      · exact hst2_sp
    have hT_rd : ((evsT.flatMap Event.accesses).filter fun da => da.write == false) = [] := by
      dsimp only [evsT, mkEvent, dataAccessesAt, _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.dataAccessesAt, c2Inst5, _root_.Lantern.RISCV64.lantern_saturating_sub.i5, c2Inst6, _root_.Lantern.RISCV64.lantern_saturating_sub.i6, pInst15]; rfl
    have hT_wr : ((evsT.flatMap Event.accesses).filter fun da => da.write == true) = [⟨true, s.reg 12#5, 8⟩] := by
      rw [show ((evsT.flatMap Event.accesses).filter fun da => da.write == true) = [⟨true, sT.reg 12#5, 8⟩] from rfl, hOutT]
    exact ⟨mt3, st3, evsT, hExecT, hLiftT, rfl, hT_tgt, hT_sp, hT_rd, hT_wr, hbt3, hat3, hst3_pc, hst3_sp⟩
  -- Shared C2 prefix steps 0..3 as _root_.Lantern.RISCV64.lantern_saturating_sub.SailStep
  have hs0_c2 : _root_.Lantern.RISCV64.lantern_saturating_sub.SailStep c2Base canRead canWrite m s m1 s1 (mkEvent s c2Inst0) := by
    refine _root_.Lantern.RISCV64.lantern_saturating_sub.SailStep.mk (to_c2_board hBoard) (to_c2_agree hAgree)
      (by rw [hPc]; simpa [BitVec.add_zero] using hWithin_c2 0 (by omega))
      c2Inst0 hm1 (to_c2_board hb1) (to_c2_agree ha1') ?_ ?_ (fun _ _ => rfl)
    · dsimp only [mkEvent, dataAccessesAt, targetAt, _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.targetAt, _root_.Lantern.RISCV64.lantern_saturating_sub.accessOf, c2Inst0, _root_.Lantern.RISCV64.lantern_saturating_sub.i0]
      simp [show _root_.Lantern.RISCV64.lantern_saturating_sub.cregReg ⟨2#3⟩ = 10#5 from rfl]
    · intro da hda
      dsimp only [_root_.Lantern.RISCV64.lantern_saturating_sub.accessOf, c2Inst0, _root_.Lantern.RISCV64.lantern_saturating_sub.i0] at hda
      simp only [show _root_.Lantern.RISCV64.lantern_saturating_sub.cregReg ⟨2#3⟩ = 10#5 from rfl, List.mem_singleton] at hda
      subst hda; exact hCR_of_span (s.reg 10#5) hACR
  have hs1_c2 : _root_.Lantern.RISCV64.lantern_saturating_sub.SailStep c2Base canRead canWrite m1 s1 m2 s2 (mkEvent s1 c2Inst1) := by
    refine _root_.Lantern.RISCV64.lantern_saturating_sub.SailStep.mk (to_c2_board hb1) (to_c2_agree ha1') (hs1_pc ▸ hWithin_c2 2 (by omega))
      c2Inst1 hm2 (to_c2_board hb2) (to_c2_agree ha2') ?_ ?_ (fun _ _ => rfl)
    · dsimp only [mkEvent, dataAccessesAt, targetAt, _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.targetAt, _root_.Lantern.RISCV64.lantern_saturating_sub.accessOf, c2Inst1, _root_.Lantern.RISCV64.lantern_saturating_sub.i1]
      simp [show _root_.Lantern.RISCV64.lantern_saturating_sub.cregReg ⟨3#3⟩ = 11#5 from rfl]
    · intro da hda
      dsimp only [_root_.Lantern.RISCV64.lantern_saturating_sub.accessOf, c2Inst1, _root_.Lantern.RISCV64.lantern_saturating_sub.i1] at hda
      simp only [show _root_.Lantern.RISCV64.lantern_saturating_sub.cregReg ⟨3#3⟩ = 11#5 from rfl, List.mem_singleton] at hda
      subst hda; dsimp only; simp only [ite_false, Bool.false_eq_true, show (11 : Reg) = 11#5 from rfl, hs1_a1]; exact hCR_of_span (s.reg 11#5) hBCR
  have hs2_c2 : _root_.Lantern.RISCV64.lantern_saturating_sub.SailStep c2Base canRead canWrite m2 s2 m3 s3 (mkEvent s2 c2Inst2) :=
    _root_.Lantern.RISCV64.lantern_saturating_sub.SailStep.mk (to_c2_board hb2) (to_c2_agree ha2') (hs2_pc ▸ hWithin_c2 4 (by omega))
      c2Inst2 hm3 (to_c2_board hb3) (to_c2_agree ha3) rfl (fun _ h => by cases h) (fun _ _ => rfl)
  have hs3_c2 : _root_.Lantern.RISCV64.lantern_saturating_sub.SailStep c2Base canRead canWrite m3 s3 m4 s4 (mkEvent s3 c2Inst3) :=
    _root_.Lantern.RISCV64.lantern_saturating_sub.SailStep.mk (to_c2_board hb3) (to_c2_agree ha3) (hs3_pc ▸ hWithin_c2 6 (by omega))
      c2Inst3 hm4_step (to_c2_board hb4) (to_c2_agree ha4') rfl (fun _ h => by cases h) (fun _ _ => by rw [hs4_mem, hs3_mem])
  have hs3_a3_nat : (s3.reg 13#5).toNat = u64At s.mem (s.reg 10#5).toNat := by
    have h13 : s3.reg 13#5 = read64Mem s.mem (s.reg 10#5) := rfl
    rw [h13]
    have h1 := read64Mem_eq_u64At s.mem (s.reg 10#5).toNat hAWin.noWrap
    rw [show addr (s.reg 10#5).toNat = s.reg 10#5 from by apply BitVec.eq_of_toNat_eq; simp [addr]] at h1
    omega
  have hs3_a4_nat : (s3.reg 14#5).toNat = u64At s.mem (s.reg 11#5).toNat := by
    have h14 : s3.reg 14#5 = read64Mem s.mem (s.reg 11#5) := rfl
    rw [h14]
    have h1 := read64Mem_eq_u64At s.mem (s.reg 11#5).toNat hBWin.noWrap
    rw [show addr (s.reg 11#5).toNat = s.reg 11#5 from by apply BitVec.eq_of_toNat_eq; simp [addr]] at h1
    omega
  have hlt_iff : s3.reg 14#5 < s3.reg 13#5 ↔ u64At s.mem (s.reg 11#5).toNat < u64At s.mem (s.reg 10#5).toNat := by
    rw [BitVec.lt_def, hs3_a4_nat, hs3_a3_nat]
  by_cases hlt : s3.reg 14#5 < s3.reg 13#5
  · -- Branch not taken: s4.pc = c2Base + 10 -> c2Inst4 -> tail
    have hlt_nat : u64At s.mem (s.reg 11#5).toNat < u64At s.mem (s.reg 10#5).toNat := hlt_iff.mp hlt
    have hs4_pc : s4.pc = c2Base + BitVec.ofNat 64 10 := by
      dsimp only [s4, cpuStep, cpuAdvance]; simp [hlt, hs3_pc, BitVec.add_assoc]
    let s5 := cpuStep s4 c2Inst4
    have hexec4 := exec_RTYPE (setNextPC m4 (cpuAdvance s4 4).pc) s4 (ha4'.regs.next _) 14#5 13#5 15#5 .SUB
    dsimp only at hexec4
    obtain ⟨m5, hm5, hb5, ha5⟩ := step_base_addi m4 s4 hb4 ha4' c2Base 20 _root_.Lantern.RISCV64.lantern_saturating_sub.linkedByte
      10 (by omega) hWin2 hAlign2 (by decide)
      (fun _ => by rw [hs4_pc]; exact hSpan2 10 4 (by decide))
      (fun _ => by rw [hs4_pc]; exact hSpan2 10 2 (by decide))
      (fun _ => by rw [hs4_pc, BitVec.add_assoc]; exact hSpan2 12 2 (by decide))
      (fun i hi => hs4_mem ▸ hCode2 i hi) hs4_pc 0x40e687b3#32
      (by rw [_root_.Lantern.RISCV64.lantern_saturating_sub.linkedByte_val_10]; rfl) (by rw [_root_.Lantern.RISCV64.lantern_saturating_sub.linkedByte_val_11]; rfl)
      (by rw [_root_.Lantern.RISCV64.lantern_saturating_sub.linkedByte_val_12]; rfl) (by rw [_root_.Lantern.RISCV64.lantern_saturating_sub.linkedByte_val_13]; rfl)
      (by decide) c2Inst4 (dec_c2_4 m4 hb4) 15#5 (s4.reg 13#5 - s4.reg 14#5) hexec4
    have hs5_def : s5 = cpuPut (cpuAdvance s4 4) 15#5 (s4.reg 13#5 - s4.reg 14#5) := rfl
    have hs5_pc : s5.pc = c2Base + BitVec.ofNat 64 14 := by
      rw [hs5_def]; dsimp only [cpuPut, cpuAdvance]; rw [hs4_pc, BitVec.add_assoc]; rfl
    have hs5_sp : s5.reg 2#5 = s.reg 2#5 := hs4_sp
    have hs5_ra : s5.reg 1#5 = raRet := hs4_ra
    have hs5_out : s5.reg 12#5 = s.reg 12#5 := hs4_a2
    have hs5_mem : s5.mem = s.mem := hs4_mem
    obtain ⟨mF, sF, evsT, hExecT, hLiftT, hLenT, hTgtT, hSpT, hRdT, hWrT, hbF, haF, hPcF, hSpF⟩ :=
      c2_tail m5 s5 hb5 ha5 hs5_pc hs5_ra hs5_sp hs5_out (fun i hi => hs5_mem ▸ hCode2 i hi)
    have hs4_c2 : _root_.Lantern.RISCV64.lantern_saturating_sub.SailStep c2Base canRead canWrite m4 s4 m5 s5 (mkEvent s4 c2Inst4) :=
      _root_.Lantern.RISCV64.lantern_saturating_sub.SailStep.mk (to_c2_board hb4) (to_c2_agree ha4') (hs4_pc ▸ hWithin_c2 10 (by omega))
        c2Inst4 hm5 (to_c2_board hb5) (to_c2_agree ha5) rfl (fun _ h => by cases h) (fun _ _ => rfl)
    let evsC2 := [mkEvent s c2Inst0, mkEvent s1 c2Inst1, mkEvent s2 c2Inst2, mkEvent s3 c2Inst3,
      mkEvent s4 c2Inst4] ++ evsT
    refine ⟨mF, sF, evsC2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hbF, haF, hPcF, hSpF⟩
    · exact _root_.Lantern.RISCV64.lantern_saturating_sub.SailExec.step
        (by rw [hPc]; simpa [BitVec.add_zero] using hNeRa_c2 0 (by omega)) hs0_c2
        (_root_.Lantern.RISCV64.lantern_saturating_sub.SailExec.step (hs1_pc ▸ hNeRa_c2 2 (by omega)) hs1_c2
          (_root_.Lantern.RISCV64.lantern_saturating_sub.SailExec.step (hs2_pc ▸ hNeRa_c2 4 (by omega)) hs2_c2
            (_root_.Lantern.RISCV64.lantern_saturating_sub.SailExec.step (hs3_pc ▸ hNeRa_c2 6 (by omega)) hs3_c2
              (_root_.Lantern.RISCV64.lantern_saturating_sub.SailExec.step (hs4_pc ▸ hNeRa_c2 10 (by omega)) hs4_c2 hExecT))))
    · intro mPost sPost evsPost hPost
      exact SailDWalk.step (by rfl) (by rfl) hm1 rfl ha1' (
        SailDWalk.step (by rfl) (by rfl) hm2 rfl ha2' (
        SailDWalk.step (by rfl) (by rfl) hm3 rfl ha3 (
        SailDWalk.step (by rfl) (by rfl) hm4_step rfl ha4' (
        SailDWalk.step (by rfl) (by rfl) hm5 rfl ha5 (hLiftT mPost sPost evsPost hPost)))))
    · simp [evsC2, hLenT, hlt_nat]
    · dsimp only [evsC2]
      rw [List.filterMap_append, hTgtT]
      dsimp only [mkEvent, targetAt, _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.targetAt, c2Inst0, _root_.Lantern.RISCV64.lantern_saturating_sub.i0, c2Inst1, _root_.Lantern.RISCV64.lantern_saturating_sub.i1, c2Inst2, _root_.Lantern.RISCV64.lantern_saturating_sub.i2,
        c2Inst3, _root_.Lantern.RISCV64.lantern_saturating_sub.i3, c2Inst4, _root_.Lantern.RISCV64.lantern_saturating_sub.i4]; rfl
    · intro ev hev
      simp only [evsC2, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with (rfl | rfl | rfl | rfl | rfl) | hevT
      · rfl
      · exact hs1_sp
      · exact hs2_sp
      · exact hs3_sp
      · exact hs4_sp
      · exact hSpT ev hevT
    · dsimp only [evsC2]
      rw [List.flatMap_append, List.filter_append, hRdT, List.append_nil]
      dsimp only [mkEvent, dataAccessesAt, _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.dataAccessesAt,
        _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.dataAccesses,
        c2Inst0, _root_.Lantern.RISCV64.lantern_saturating_sub.i0, c2Inst1, _root_.Lantern.RISCV64.lantern_saturating_sub.i1,
        c2Inst2, _root_.Lantern.RISCV64.lantern_saturating_sub.i2, c2Inst3, _root_.Lantern.RISCV64.lantern_saturating_sub.i3, c2Inst4, _root_.Lantern.RISCV64.lantern_saturating_sub.i4]
      simp [List.flatMap, hs1_a1]
    · dsimp only [evsC2]
      rw [List.flatMap_append, List.filter_append, hWrT]
      dsimp only [mkEvent, dataAccessesAt, _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.dataAccessesAt, c2Inst0, _root_.Lantern.RISCV64.lantern_saturating_sub.i0, c2Inst1, _root_.Lantern.RISCV64.lantern_saturating_sub.i1,
        c2Inst2, _root_.Lantern.RISCV64.lantern_saturating_sub.i2, c2Inst3, _root_.Lantern.RISCV64.lantern_saturating_sub.i3, c2Inst4, _root_.Lantern.RISCV64.lantern_saturating_sub.i4]
      rfl
  · -- Branch taken: s4.pc = c2Base + 14 -> tail directly
    have hge_nat : ¬(u64At s.mem (s.reg 11#5).toNat < u64At s.mem (s.reg 10#5).toNat) :=
      fun h => hlt (hlt_iff.mpr h)
    have hs4_pc : s4.pc = c2Base + BitVec.ofNat 64 14 := by
      rw [hs4_def]; simp [hlt, hs3_pc, BitVec.add_assoc]
    obtain ⟨mF, sF, evsT, hExecT, hLiftT, hLenT, hTgtT, hSpT, hRdT, hWrT, hbF, haF, hPcF, hSpF⟩ :=
      c2_tail m4 s4 hb4 ha4' hs4_pc hs4_ra hs4_sp hs4_a2 (fun i hi => hs4_mem ▸ hCode2 i hi)
    let evsC2 := [mkEvent s c2Inst0, mkEvent s1 c2Inst1, mkEvent s2 c2Inst2, mkEvent s3 c2Inst3] ++ evsT
    refine ⟨mF, sF, evsC2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hbF, haF, hPcF, hSpF⟩
    · exact _root_.Lantern.RISCV64.lantern_saturating_sub.SailExec.step
        (by rw [hPc]; simpa [BitVec.add_zero] using hNeRa_c2 0 (by omega)) hs0_c2
        (_root_.Lantern.RISCV64.lantern_saturating_sub.SailExec.step (hs1_pc ▸ hNeRa_c2 2 (by omega)) hs1_c2
          (_root_.Lantern.RISCV64.lantern_saturating_sub.SailExec.step (hs2_pc ▸ hNeRa_c2 4 (by omega)) hs2_c2
            (_root_.Lantern.RISCV64.lantern_saturating_sub.SailExec.step (hs3_pc ▸ hNeRa_c2 6 (by omega)) hs3_c2 hExecT)))
    · intro mPost sPost evsPost hPost
      exact SailDWalk.step (by rfl) (by rfl) hm1 rfl ha1' (
        SailDWalk.step (by rfl) (by rfl) hm2 rfl ha2' (
        SailDWalk.step (by rfl) (by rfl) hm3 rfl ha3 (
        SailDWalk.step (by rfl) (by rfl) hm4_step rfl ha4' (hLiftT mPost sPost evsPost hPost))))
    · simp [evsC2, hLenT, hge_nat]
    · dsimp only [evsC2]
      rw [List.filterMap_append, hTgtT]
      dsimp only [mkEvent, targetAt, _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.targetAt, c2Inst0, _root_.Lantern.RISCV64.lantern_saturating_sub.i0, c2Inst1, _root_.Lantern.RISCV64.lantern_saturating_sub.i1, c2Inst2, _root_.Lantern.RISCV64.lantern_saturating_sub.i2,
        c2Inst3, _root_.Lantern.RISCV64.lantern_saturating_sub.i3]; rfl
    · intro ev hev
      simp only [evsC2, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with (rfl | rfl | rfl | rfl) | hevT
      · rfl
      · exact hs1_sp
      · exact hs2_sp
      · exact hs3_sp
      · exact hSpT ev hevT
    · dsimp only [evsC2]
      rw [List.flatMap_append, List.filter_append, hRdT, List.append_nil]
      dsimp only [mkEvent, dataAccessesAt, _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.dataAccessesAt,
        _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.dataAccesses,
        c2Inst0, _root_.Lantern.RISCV64.lantern_saturating_sub.i0, c2Inst1, _root_.Lantern.RISCV64.lantern_saturating_sub.i1,
        c2Inst2, _root_.Lantern.RISCV64.lantern_saturating_sub.i2, c2Inst3, _root_.Lantern.RISCV64.lantern_saturating_sub.i3]
      simp [List.flatMap, hs1_a1]
    · dsimp only [evsC2]
      rw [List.flatMap_append, List.filter_append, hWrT]
      dsimp only [mkEvent, dataAccessesAt, _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.dataAccessesAt, c2Inst0, _root_.Lantern.RISCV64.lantern_saturating_sub.i0, c2Inst1, _root_.Lantern.RISCV64.lantern_saturating_sub.i1,
        c2Inst2, _root_.Lantern.RISCV64.lantern_saturating_sub.i2, c2Inst3, _root_.Lantern.RISCV64.lantern_saturating_sub.i3]
      rfl

/-! ## Main Evaluation Theorem (`eval_fn`) -/

private theorem addr_add_toNat_8 {base : Addr} (hfit : base.toNat + 8 ≤ 2 ^ 64)
    (j : Nat) (hj : j < 8) :
    (base + BitVec.ofNat 64 j).toNat = base.toNat + j := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem foldl_max_le (xs : List Nat) (init bound : Nat)
    (hi : init ≤ bound) (hx : ∀ x ∈ xs, x ≤ bound) :
    xs.foldl max init ≤ bound := by
  induction xs generalizing init with
  | nil => exact hi
  | cons x xs ih =>
    apply ih
    · exact Nat.max_le.mpr ⟨hi, hx x (by simp)⟩
    · intro y hy; exact hx y (by simp [hy])

private theorem u64At_of_sameBytes (m₁ m₂ : Lantern.Reference.Memory) (a : Nat)
    (h : ∀ k < 8, m₁ (BitVec.ofNat 64 (a + k)) = m₂ (BitVec.ofNat 64 (a + k))) :
    u64At m₁ a = u64At m₂ a := by
  simp only [u64At, readLE, byteAt, addr, Nat.add_assoc]
  have h0 := h 0 (by omega); simp only [Nat.add_zero] at h0
  have h1 := h 1 (by omega); have h2 := h 2 (by omega); have h3 := h 3 (by omega)
  have h4 := h 4 (by omega); have h5 := h 5 (by omega); have h6 := h 6 (by omega); have h7 := h 7 (by omega)
  rw [h0, h1, h2, h3, h4, h5, h6, h7]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (_hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.stackBound .riscv64 m a) (spec.readable m a) (spec.writable m a) e m)
    (hpreset : HasCalleePreset e a.preset) :
    ∃ fSail fCpu evs, SailDWalk e.canRead 0 e.sail e.cpu fSail fCpu evs ∧
      spec.Guarantees .riscv64 stepBound (stack e) m a (project e fCpu evs) ∧
      Returned e ⟨fSail, fCpu⟩ ∧
      dataBytes e false evs =
        (DataAccess.addresses ⟨false, BitVec.ofNat 64 a.state + 48#64, 8⟩).filter
          (fun p => !decide (stack e p) && !decide (image e p)) ∧
      dataBytes e true evs = DataAccess.addresses ⟨true, BitVec.ofNat 64 a.out, 8⟩ ∧
      calls e evs = ["lantern_get_current_epoch", "lantern_compute_epoch_at_slot", "lantern_saturating_sub"] ∧
      evs.length = (if 1 < GetCurrentEpoch.ref a.preset m a.state then 37 else 36) := by
  rcases hpreset with ⟨hText, hEo, hBoard, hView, hImgRead, hRamWin, hExecRun,
    c1Base, c2Base, c3Base, hi1, hi2, hi3, lo1, lo2, lo3,
    _, hName1, hName2, hName3, hReach1, hReach2, hReach3, hPlaced,
    hWin1, hAlign1, hCR1, hProps1, hCode1,
    hWin3, hAlign3, hCR3, hProps3, hCode3,
    hWin2, hAlign2, hCR2, hProps2, hCode2⟩
  rcases (hPlaced ▸ hadm.placed) with ⟨hWinMain, hAlignMain, hCodeMain⟩
  have hBytesSz : bytes0.size = 40 := rfl
  have hs_al := hent.1
  have hs_fit := hent.2.1
  have ho_al := hent.2.2.1
  have ho_fit := hent.2.2.2.1
  have hRunPc := hadm.pc
  have hPc0 : e.cpu.pc = e.base := by simpa [hEo] using hRunPc
  have hMem0 : e.cpu.mem = m := funext hadm.memory
  have hSp16 : (e.cpu.reg 2#5).toNat % 16 = 0 := by simpa [CPU.reg] using hadm.spAligned
  have hSb : e.bound = 64 := hadm.stackBound
  have hSp64 : 64 ≤ (e.cpu.reg 2#5).toNat := by
    have hram := hadm.stackRAM
    change 0x80000000 + 64 ≤ (e.cpu.reg 2#5).toNat ∧ (e.cpu.reg 2#5).toNat ≤ 0x100000000 at hram
    omega
  have hRa2 : (e.cpu.reg 1#5).toNat % 2 = 0 := hadm.raEven
  have hArg0 : e.cpu.reg 10#5 = BitVec.ofNat 64 a.state := by
    simpa [argsList] using hadm.argRegs 0 (by simp [argsList])
  have hArg1 : e.cpu.reg 11#5 = BitVec.ofNat 64 a.out := by
    simpa [argsList] using hadm.argRegs 1 (by simp [argsList])
  have hSpSubNat : ∀ k, k ≤ 64 → (e.cpu.reg 2#5 - BitVec.ofNat 64 k).toNat = (e.cpu.reg 2#5).toNat - k := fun k hk => by
    have hlt := (e.cpu.reg 2#5).isLt
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hSpAligned : (e.cpu.reg 2#5).toNat % 16 = 0 := hadm.spAligned
  have hSpWin64 : 0x80000000 ≤ (e.cpu.reg 2#5).toNat - 64 ∧ (e.cpu.reg 2#5).toNat ≤ 0x100000000 := by
    have hram := hadm.stackRAM
    change 0x80000000 + 64 ≤ (e.cpu.reg 2#5).toNat ∧ (e.cpu.reg 2#5).toNat ≤ 0x100000000 at hram
    exact ⟨by omega, by omega⟩
  have hStkWin : ∀ k, 8 ≤ k → k ≤ 64 → RAMWindow (e.cpu.reg 2#5 - BitVec.ofNat 64 k) 8 := fun k hk1 hk2 => by
    have hsub := hSpSubNat k hk2
    exact ⟨by rw [hsub]; omega, by rw [hsub]; omega⟩
  have hStkAlign : ∀ k, 8 ≤ k → k ≤ 64 → k % 8 = 0 → (e.cpu.reg 2#5 - BitVec.ofNat 64 k).toNat % 8 = 0 :=
    fun k hk1 hk2 hm8 => by rw [hSpSubNat k hk2]; omega
  have hStkIn : ∀ k, 8 ≤ k → k ≤ 64 → ∀ j < 8, stack e (e.cpu.reg 2#5 - BitVec.ofNat 64 k + BitVec.ofNat 64 j) :=
    fun k hk1 hk2 j hj => by
      have hw := hStkWin k hk1 hk2
      have hsub := hSpSubNat k hk2
      unfold stack
      change (e.cpu.reg 2#5).toNat - e.bound ≤ _ ∧ _ < (e.cpu.reg 2#5).toNat
      rw [hSb, addr_add_toNat_8 hw.noWrap j hj, hsub]; omega
  have hStkCR : ∀ k, 8 ≤ k → k ≤ 64 → canReadSpan e.canRead (e.cpu.reg 2#5 - BitVec.ofNat 64 k) 8 = true :=
    fun k hk1 hk2 => canReadSpan_of_forall _ 8 fun j hj => (hadm.stackPerm _ (hStkIn k hk1 hk2 j hj)).1
  have hStkWithin : ∀ k, 8 ≤ k → k ≤ 64 → ∀ q, Within (e.cpu.reg 2#5 - BitVec.ofNat 64 k).toNat 8 q → stack e q :=
    fun k hk1 hk2 q hq => by
      unfold Within at hq; unfold stack
      change (e.cpu.reg 2#5).toNat - e.bound ≤ q.toNat ∧ q.toNat < (e.cpu.reg 2#5).toNat
      rw [hSb]; rw [hSpSubNat k hk2] at hq; omega
  have hStkDisjImg : ∀ k, 8 ≤ k → k ≤ 64 → ∀ q, Within (e.cpu.reg 2#5 - BitVec.ofNat 64 k).toNat 8 q → ¬image e q :=
    fun k hk1 hk2 q hq him => (hadm.stackApart q (hStkWithin k hk1 hk2 q hq)).1 him
  have hStkDisjC1 : ∀ k, 8 ≤ k → k ≤ 64 → ∀ q, Within (e.cpu.reg 2#5 - BitVec.ofNat 64 k).toNat 8 q →
      ¬Within c1Base.toNat 24 q := fun k hk1 hk2 q hq hc1 =>
    (hProps1 q hc1).2.1 (hStkWithin k hk1 hk2 q hq)
  have hStkDisjC3 : ∀ k, 8 ≤ k → k ≤ 64 → ∀ q, Within (e.cpu.reg 2#5 - BitVec.ofNat 64 k).toNat 8 q →
      ¬Within c3Base.toNat 10 q := fun k hk1 hk2 q hq hc3 =>
    (hProps3 q hc3).2.1 (hStkWithin k hk1 hk2 q hq)
  have hStkDisjC2 : ∀ k, 8 ≤ k → k ≤ 64 → ∀ q, Within (e.cpu.reg 2#5 - BitVec.ofNat 64 k).toNat 8 q →
      ¬Within c2Base.toNat 20 q := fun k hk1 hk2 q hq hc2 =>
    (hProps2 q hc2).2.1 (hStkWithin k hk1 hk2 q hq)
  have hCodeDisjStk : ∀ (b : Addr) (n : Nat), (∀ q, Within b.toNat n q → ¬stack e q) →
      RAMWindow b n → ∀ i < n, ¬stack e (b + BitVec.ofNat 64 i) := fun b n hn hw i hi => by
    apply hn; unfold Within; have := hw.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hMainSpan : ∀ off lim, off + lim ≤ 40 →
      canReadSpan e.canRead (e.base + BitVec.ofNat 64 off) lim = true := fun off lim hle => by
    apply canReadSpan_of_forall; intro j hj
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    apply (hImgRead ▸ hadm.imageRead); unfold image Within; rw [hText, hBytesSz]; have := hWinMain.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hMainCode0 : ∀ i < 40, e.cpu.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i := hCodeMain
  let tmp1Addr := e.cpu.reg 2#5 - 40#64
  let tmp2Addr := e.cpu.reg 2#5 - 32#64
  have h48_neg : (e.cpu.reg 2#5) + (0xfd0#12 : BitVec 12).signExtend 64 = e.cpu.reg 2#5 - 48#64 := by
    rw [show (0xfd0#12 : BitVec 12).signExtend 64 = (-48#64 : BitVec 64) from by decide, ← BitVec.sub_eq_add_neg]
  have h48_add32 : (e.cpu.reg 2#5 - 48#64) + 32#64 = e.cpu.reg 2#5 - 16#64 := by
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, show (-48#64 : BitVec 64) + 32#64 = -16#64 from by decide, ← BitVec.sub_eq_add_neg]
  have h48_add16 : (e.cpu.reg 2#5 - 48#64) + 16#64 = tmp2Addr := by
    dsimp only [tmp2Addr]; rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, show (-48#64 : BitVec 64) + 16#64 = -32#64 from by decide, ← BitVec.sub_eq_add_neg]
  have h48_add8 : (e.cpu.reg 2#5 - 48#64) + 8#64 = tmp1Addr := by
    dsimp only [tmp1Addr]; rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, show (-48#64 : BitVec 64) + 8#64 = -40#64 from by decide, ← BitVec.sub_eq_add_neg]
  have h48_add48 : (e.cpu.reg 2#5 - 48#64) + (0x030#12 : BitVec 12).signExtend 64 = e.cpu.reg 2#5 := by
    rw [show (0x030#12 : BitVec 12).signExtend 64 = 48#64 from by decide]; exact BitVec.sub_add_cancel _ _
  -- Step p0: +0x00 c.addi16sp sp, -48
  obtain ⟨s1, hs1_val⟩ : ∃ s1, s1 = cpuStep e.cpu pInst0 := ⟨_, rfl⟩
  obtain ⟨m1, hm1, hb1, ha1⟩ := step_rvc_gpr e.sail e.cpu (hBoard ▸ hadm.board) (hView ▸ hadm.view) e.base 40 (linkedByte hi1 lo1 hi2 lo2)
    0 (by omega) hWinMain hAlignMain (by decide)
    (by rw [hPc0]; simpa [BitVec.add_zero] using hMainSpan 0 2 (by decide))
    (fun _ => by rw [hPc0]; simpa [BitVec.add_zero] using hMainSpan 0 4 (by decide))
    hMainCode0 (by rw [hPc0, BitVec.add_zero]) 0x7179#16 (by simp [linkedByte]; decide) (by decide)
    pInst0 (.Make_instruction_I (.ITYPE (0xfd0#12, .Regidx 2#5, .Regidx 2#5, .ADDI)))
    2#5 (e.cpu.reg 2#5 + (0xfd0#12 : BitVec 12).signExtend 64)
    (dec_p0 e.sail (hBoard ▸ hadm.board)) (by dsimp only [executeSupported, executeScalar, pInst0]; rfl)
    (exec_ITYPE (setNextPC e.sail (cpuAdvance e.cpu 2).pc) e.cpu ((hView ▸ hadm.view).regs.next _) 0xfd0#12 2#5 2#5 .ADDI)
  have hs1_def : s1 = cpuPut (cpuAdvance e.cpu 2) 2#5 (e.cpu.reg 2#5 + (0xfd0#12 : BitVec 12).signExtend 64) := by
    rw [hs1_val]; exact cpuStep_p0 e.cpu
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 2 := by
    rw [hs1_def]; dsimp only [cpuPut, writeRegCpu, cpuAdvance]; rw [hPc0]; rfl
  have hs1_sp : s1.reg 2#5 = e.cpu.reg 2#5 - 48#64 := by
    rw [hs1_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide)]; exact h48_neg
  have hs1_ra : s1.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs1_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg]
  have hs1_a0 : s1.reg 10#5 = BitVec.ofNat 64 a.state := by
    rw [hs1_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg]; exact hArg0
  have hs1_a1 : s1.reg 11#5 = BitVec.ofNat 64 a.out := by
    rw [hs1_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg]; exact hArg1
  have hs1_mem : s1.mem = e.cpu.mem := by rw [hs1_def]; rfl
  have ha1' : StateAgrees e.canRead m1 s1 := hs1_def.symm ▸ ha1
  -- Step p1: +0x02 c.sdsp ra, 32(sp) -> writes sp0 - 16
  obtain ⟨s2, hs2_val⟩ : ∃ s2, s2 = cpuStep s1 pInst1 := ⟨_, rfl⟩
  have hWinS_p1 : RAMWindow (s1.reg 2#5 + (32#12 : BitVec 12).signExtend 64) 8 := by
    rw [hs1_sp, show (32#12 : BitVec 12).signExtend 64 = 32#64 from rfl, h48_add32]; exact hStkWin 16 (by omega) (by omega)
  have hAlignS_p1 : (s1.reg 2#5 + (32#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [hs1_sp, show (32#12 : BitVec 12).signExtend 64 = 32#64 from rfl, h48_add32]; exact hStkAlign 16 (by omega) (by omega) (by decide)
  obtain ⟨m2, hm2, hb2, ha2⟩ := step_rvc_store8 m1 s1 hb1 ha1' e.base 40 (linkedByte hi1 lo1 hi2 lo2)
    2 (by omega) hWinMain hAlignMain (by decide)
    (by rw [hs1_pc]; exact hMainSpan 2 2 (by decide))
    (fun h => by
      rw [hs1_pc] at h
      have hf := is_aligned4_false_of_mod4_eq2
        (mod4_eq2_of_base hAlignMain (off := 2) (by have := hWinMain.noWrap; unfold Fits at this; omega) (by decide))
      rw [h] at hf; cases hf)
    (fun i hi => hs1_mem ▸ hMainCode0 i hi) hs1_pc 0xf006#16 (by simp [linkedByte]; decide) (by decide)
    pInst1 1#5 2#5 32#12 (dec_p1 m1 hb1) (by dsimp only [executeSupported, executeScalar, pInst1]; rfl) hWinS_p1 hAlignS_p1
  have hs2_def : s2 = { cpuAdvance s1 2 with mem := memWrite64 s1.mem (s1.reg 2#5 + 32#64) (s1.reg 1#5) } := by
    rw [hs2_val]; exact cpuStep_p1 s1
  have ha2' : StateAgrees e.canRead m2 s2 := by
    rw [hs2_def]; simpa only [show (32#12 : BitVec 12).signExtend 64 = 32#64 from rfl] using ha2
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 4 := by
    rw [hs2_def]; dsimp only [cpuAdvance]; rw [hs1_pc, BitVec.add_assoc]; rfl
  have hs2_sp : s2.reg 2#5 = e.cpu.reg 2#5 - 48#64 := by
    change s2.regs 2#5 = e.cpu.reg 2#5 - 48#64; rw [hs2_def]; exact hs1_sp
  have hs2_a0 : s2.reg 10#5 = BitVec.ofNat 64 a.state := by
    change s2.regs 10#5 = BitVec.ofNat 64 a.state; rw [hs2_def]; exact hs1_a0
  have hs2_a1 : s2.reg 11#5 = BitVec.ofNat 64 a.out := by
    change s2.regs 11#5 = BitVec.ofNat 64 a.out; rw [hs2_def]; exact hs1_a1
  have hs2_mem_eq : s2.mem = memWrite64 e.cpu.mem (e.cpu.reg 2#5 - 16#64) (e.cpu.reg 1#5) := by
    rw [hs2_def]; dsimp only [cpuAdvance]; rw [hs1_sp, hs1_ra, hs1_mem, h48_add32]
  -- Step p2: +0x04 c.sdsp a1, 0(sp) -> writes sp0 - 48
  obtain ⟨s3, hs3_val⟩ : ∃ s3, s3 = cpuStep s2 pInst2 := ⟨_, rfl⟩
  have hWinS_p2 : RAMWindow (s2.reg 2#5 + (0#12 : BitVec 12).signExtend 64) 8 := by
    rw [hs2_sp, show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]; exact hStkWin 48 (by omega) (by omega)
  have hAlignS_p2 : (s2.reg 2#5 + (0#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [hs2_sp, show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]; exact hStkAlign 48 (by omega) (by omega) (by decide)
  have hs2_main : ∀ i < 40, s2.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i := fun i hi => by
    rw [hs2_mem_eq, memWrite64_outside _ _ _ (hStkWin 16 (by omega) (by omega)).noWrap]
    · exact hCodeMain i hi
    · intro hw; exact hStkDisjImg 16 (by omega) (by omega) _ hw (by
        unfold image Within; rw [hText, hBytesSz]; have := hWinMain.noWrap
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega)
  obtain ⟨m3, hm3, hb3, ha3⟩ := step_rvc_store8 m2 s2 hb2 ha2' e.base 40 (linkedByte hi1 lo1 hi2 lo2)
    4 (by omega) hWinMain hAlignMain (by decide)
    (by rw [hs2_pc]; exact hMainSpan 4 2 (by decide))
    (fun _ => by rw [hs2_pc]; exact hMainSpan 4 4 (by decide))
    hs2_main hs2_pc 0xe02e#16 (by simp [linkedByte]; decide) (by decide)
    pInst2 11#5 2#5 0#12 (dec_p2 m2 hb2) (by dsimp only [executeSupported, executeScalar, pInst2]; rfl) hWinS_p2 hAlignS_p2
  have hs3_def : s3 = { cpuAdvance s2 2 with mem := memWrite64 s2.mem (s2.reg 2#5) (s2.reg 11#5) } := by
    rw [hs3_val]; exact cpuStep_p2 s2
  have ha3' : StateAgrees e.canRead m3 s3 := by
    rw [hs3_def]; simpa only [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero] using ha3
  have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 6 := by
    rw [hs3_def]; dsimp only [cpuAdvance]; rw [hs2_pc, BitVec.add_assoc]; rfl
  have hs3_sp : s3.reg 2#5 = e.cpu.reg 2#5 - 48#64 := by
    change s3.regs 2#5 = e.cpu.reg 2#5 - 48#64; rw [hs3_def]; exact hs2_sp
  have hs3_a0 : s3.reg 10#5 = BitVec.ofNat 64 a.state := by
    change s3.regs 10#5 = BitVec.ofNat 64 a.state; rw [hs3_def]; exact hs2_a0
  have hs3_mem_eq : s3.mem = memWrite64 s2.mem (e.cpu.reg 2#5 - 48#64) (BitVec.ofNat 64 a.out) := by
    rw [hs3_def]; dsimp only [cpuAdvance]; rw [hs2_sp, hs2_a1]
  -- Step p3: +0x06 c.addi4spn a1, sp, 8 -> a1 = tmp1Addr
  obtain ⟨s4, hs4_val⟩ : ∃ s4, s4 = cpuStep s3 pInst3 := ⟨_, rfl⟩
  have hs3_main : ∀ i < 40, s3.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i := fun i hi => by
    rw [hs3_mem_eq, memWrite64_outside _ _ _ (hStkWin 48 (by omega) (by omega)).noWrap]
    · exact hs2_main i hi
    · intro hw; exact hStkDisjImg 48 (by omega) (by omega) _ hw (by
        unfold image Within; rw [hText, hBytesSz]; have := hWinMain.noWrap
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega)
  obtain ⟨m4, hm4, hb4, ha4⟩ := step_rvc_gpr m3 s3 hb3 ha3' e.base 40 (linkedByte hi1 lo1 hi2 lo2)
    6 (by omega) hWinMain hAlignMain (by decide)
    (by rw [hs3_pc]; exact hMainSpan 6 2 (by decide))
    (fun h => by
      rw [hs3_pc] at h
      have hf := is_aligned4_false_of_mod4_eq2
        (mod4_eq2_of_base hAlignMain (off := 6) (by have := hWinMain.noWrap; unfold Fits at this; omega) (by decide))
      rw [h] at hf; cases hf)
    hs3_main hs3_pc 0x002c#16 (by simp [linkedByte]; decide) (by decide)
    pInst3 (.Make_instruction_I (.ITYPE (8#12, .Regidx 2#5, .Regidx 11#5, .ADDI)))
    11#5 (s3.reg 2#5 + 8#64)
    (dec_p3 m3 hb3) (by dsimp only [executeSupported, executeScalar, pInst3]; rfl)
    (by simpa only [show (8#12 : BitVec 12).signExtend 64 = 8#64 from rfl] using
      exec_ITYPE (setNextPC m3 (cpuAdvance s3 2).pc) s3 (ha3'.regs.next _) 8#12 2#5 11#5 .ADDI)
  have hs4_def : s4 = cpuPut (cpuAdvance s3 2) 11#5 (s3.reg 2#5 + 8#64) := by rw [hs4_val]; exact cpuStep_p3 s3
  have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 8 := by
    rw [hs4_def]; dsimp only [cpuPut, writeRegCpu, cpuAdvance]; rw [hs3_pc, BitVec.add_assoc]; rfl
  have hs4_sp : s4.reg 2#5 = e.cpu.reg 2#5 - 48#64 := by
    rw [hs4_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs3_sp]
  have hs4_a0 : s4.reg 10#5 = BitVec.ofNat 64 a.state := by
    rw [hs4_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs3_a0]
  have hs4_a1 : s4.reg 11#5 = tmp1Addr := by
    rw [hs4_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide), hs3_sp, h48_add8]
  have hs4_mem : s4.mem = s3.mem := by rw [hs4_def]; rfl
  have ha4' : StateAgrees e.canRead m4 s4 := hs4_def.symm ▸ ha4
  -- Step p4: +0x08 auipc ra, hi1
  obtain ⟨s5, hs5_val⟩ : ∃ s5, s5 = cpuStep s4 (pInst4 hi1) := ⟨_, rfl⟩
  have hs4_main : ∀ i < 40, s4.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i := fun i hi => by
    rw [hs4_mem]; exact hs3_main i hi
  obtain ⟨m5, hm5, hb5, ha5⟩ := step_base_auipc m4 s4 hb4 ha4' e.base 40 (linkedByte hi1 lo1 hi2 lo2)
    8 (by omega) hWinMain hAlignMain (by decide)
    (fun _ => by rw [hs4_pc]; exact hMainSpan 8 4 (by decide))
    (fun _ => by rw [hs4_pc]; exact hMainSpan 8 2 (by decide))
    (fun _ => by rw [hs4_pc, BitVec.add_assoc]; exact hMainSpan 10 2 (by decide))
    hs4_main hs4_pc hi1
    (by simp [linkedByte, auipcWord]) (by simp [linkedByte, auipcWord]) (by simp [linkedByte, auipcWord]) (by simp [linkedByte, auipcWord])
  have hs5_def : s5 = cpuPut (cpuAdvance s4 4) 1#5 (s4.pc + (hi1 +++ 0#12).signExtend 64) := by
    rw [hs5_val]; exact cpuStep_p4 s4 hi1
  have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 12 := by
    rw [hs5_def]; dsimp only [cpuPut, writeRegCpu, cpuAdvance]; rw [hs4_pc, BitVec.add_assoc]; rfl
  have hs5_ra : s5.reg 1#5 = e.base + 8#64 + (hi1.signExtend 64 <<< 12) := by
    rw [hs5_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide), hs4_pc, signExtend_auipc_shift hi1]
  have hs5_sp : s5.reg 2#5 = e.cpu.reg 2#5 - 48#64 := by
    rw [hs5_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs4_sp]
  have hs5_a0 : s5.reg 10#5 = BitVec.ofNat 64 a.state := by
    rw [hs5_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs4_a0]
  have hs5_a1 : s5.reg 11#5 = tmp1Addr := by
    rw [hs5_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs4_a1]
  have hs5_mem : s5.mem = s3.mem := by
    rw [hs5_def]
    have h54 : (cpuPut (cpuAdvance s4 4) 1#5 (s4.pc + (hi1 +++ 0#12).signExtend 64)).mem = s4.mem := rfl
    rw [h54]
    exact hs4_mem
  have ha5' : StateAgrees e.canRead m5 s5 := hs5_def.symm ▸ ha5
  -- Step p5: +0x0c jalr ra, lo1(ra) -> calls c1Base, ra = e.base + 16#64
  obtain ⟨s6, hs6_val⟩ : ∃ s6, s6 = cpuStep s5 (pInst5 lo1) := ⟨_, rfl⟩
  have hTgt1 : s5.reg 1#5 + lo1.signExtend 64 = c1Base := by rw [hs5_ra]; exact hReach1
  have hTgt1_2 : (s5.reg 1#5 + lo1.signExtend 64).toNat % 2 = 0 := by rw [hTgt1]; omega
  obtain ⟨m6, hm6, hb6, ha6⟩ := step_base_jalr m5 s5 hb5 ha5' e.base 40 (linkedByte hi1 lo1 hi2 lo2)
    12 (by omega) hWinMain hAlignMain (by decide)
    (fun _ => by rw [hs5_pc]; exact hMainSpan 12 4 (by decide))
    (fun _ => by rw [hs5_pc]; exact hMainSpan 12 2 (by decide))
    (fun _ => by rw [hs5_pc, BitVec.add_assoc]; exact hMainSpan 14 2 (by decide))
    (fun i hi => by rw [hs5_mem, ← hs4_mem]; exact hs4_main i hi) hs5_pc lo1
    (by simp [linkedByte, jalrWord]) (by simp [linkedByte, jalrWord]) (by simp [linkedByte, jalrWord]) (by simp [linkedByte, jalrWord]) hTgt1_2
  have hs6_def : s6 = { cpuPut s5 1#5 (cpuAdvance s5 4).pc with
      pc := Sail.BitVec.update (s5.reg 1#5 + lo1.signExtend 64) 0 0#1 } := by
    rw [hs6_val]; exact cpuStep_p5 s5 lo1
  have ha6' : StateAgrees e.canRead m6 s6 := by
    have heq : { cpuPut s5 1#5 (cpuAdvance s5 4).pc with pc := s5.reg 1#5 + lo1.signExtend 64 } = s6 := by
      rw [hs6_def, sail_update_even _ hTgt1_2]
    exact heq ▸ ha6
  have hs6_pc : s6.pc = c1Base := by rw [hs6_def]; dsimp only; rw [sail_update_even _ hTgt1_2, hTgt1]
  have hs6_ra : s6.reg 1#5 = e.base + BitVec.ofNat 64 16 := by
    rw [hs6_def, cpu_with_pc_reg, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide)]
    dsimp only [cpuAdvance]; rw [hs5_pc, BitVec.add_assoc]; rfl
  have hs6_sp : s6.reg 2#5 = e.cpu.reg 2#5 - 48#64 := by
    rw [hs6_def, cpu_with_pc_reg, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), hs5_sp]
  have hs6_a0 : s6.reg 10#5 = BitVec.ofNat 64 a.state := by
    rw [hs6_def, cpu_with_pc_reg, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), hs5_a0]
  have hs6_a1 : s6.reg 11#5 = tmp1Addr := by
    rw [hs6_def, cpu_with_pc_reg, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), hs5_a1]
  have hs6_mem : s6.mem = s3.mem := by rw [hs6_def]; exact hs5_mem
  have hs6_out : ∀ q, ¬stack e q → s6.mem q = m q := fun q hns => by
    rw [hs6_mem, hs3_mem_eq, memWrite64_outside _ _ _ (hStkWin 48 (by omega) (by omega)).noWrap _
      (fun hw => hns (hStkWithin 48 (by omega) (by omega) _ hw)),
      hs2_mem_eq, memWrite64_outside _ _ _ (hStkWin 16 (by omega) (by omega)).noWrap _
      (fun hw => hns (hStkWithin 16 (by omega) (by omega) _ hw)),
      hMem0]
  have hc1_sz : _root_.Lantern.Models.RISCV64.lantern_get_current_epoch.bytes0.size = 22 := rfl
  have hs6_code1 : ∀ i < _root_.Lantern.Models.RISCV64.lantern_get_current_epoch.bytes0.size, s6.mem (c1Base + BitVec.ofNat 64 i) = _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.linkedByte hi3 lo3 i := fun i hi => by
    have hi24 : i < 24 := by rw [hc1_sz] at hi; omega
    have hns := hCodeDisjStk c1Base 24 (fun q hq => (hProps1 q hq).2.1) hWin1 i hi24
    rw [hs6_out _ hns, ← hMem0]; exact hCode1 i hi
  have hs6_code3 : ∀ i < (_root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.presetBytes a.preset).size,
      s6.mem (c3Base + BitVec.ofNat 64 i) = (_root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.presetBytes a.preset)[i]!.toBitVec := fun i hi => by
    have hc3sz : (_root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.presetBytes a.preset).size = 10 := by cases a.preset <;> rfl
    have hns : ¬stack e (c3Base + BitVec.ofNat 64 i) := by
      apply (hProps3 _ _).2.1; unfold Within; have := hWin3.noWrap
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [hs6_out _ hns, ← hMem0]; exact hCode3 i hi
  have hs6_code2 : ∀ i < 20, s6.mem (c2Base + BitVec.ofNat 64 i) = _root_.Lantern.RISCV64.lantern_saturating_sub.linkedByte i := fun i hi => by
    have hns := hCodeDisjStk c2Base 20 (fun q hq => (hProps2 q hq).2.1) hWin2 i hi
    rw [hs6_out _ hns, ← hMem0]; exact hCode2 i hi
  have hs6_main : ∀ i < 40, s6.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i := fun i hi => by
    rw [hs6_mem, ← hs4_mem]; exact hs4_main i hi
  -- Execute Callee 1 + Callee 3 via `c1_run` AND compose `_root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.equal`
  have hc1_apart : Apart tmp1Addr.toNat 8 a.state (GetCurrentEpoch.beaconStateMinBytes a.preset) := by
    have hmin : 0 < GetCurrentEpoch.beaconStateMinBytes a.preset := by cases a.preset <;> decide
    have hfit_tmp1 : Fits tmp1Addr.toNat 8 := (hStkWin 40 (by omega) (by omega)).noWrap
    by_cases h1 : tmp1Addr.toNat + 8 ≤ a.state
    · exact Or.inl h1
    · by_cases h2 : a.state + GetCurrentEpoch.beaconStateMinBytes a.preset ≤ tmp1Addr.toNat
      · exact Or.inr h2
      · exfalso
        let q := BitVec.ofNat 64 (max tmp1Addr.toNat a.state)
        have hq : q.toNat = max tmp1Addr.toNat a.state := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit_tmp1 hs_fit; omega)]
        have hqt : Within tmp1Addr.toNat 8 q := by unfold Within; rw [hq]; omega
        have hqs : Within a.state (GetCurrentEpoch.beaconStateMinBytes a.preset) q := by unfold Within; rw [hq]; omega
        exact (hadm.stackApart q (hStkWithin 40 (by omega) (by omega) q hqt)).2.1 hqs
  let c1Args : GetCurrentEpoch.Args := ⟨a.preset, a.state, tmp1Addr.toNat⟩
  have hc1Ent : GetCurrentEpoch.spec.entry s6.mem c1Args :=
    ⟨hs_al, hs_fit, hStkAlign 40 (by omega) (by omega) (by decide),
      (hStkWin 40 (by omega) (by omega)).noWrap, hc1_apart⟩
  let eC1 : Env :=
    { sail := m6, cpu := s6, base := c1Base, textBytes := 22, entryOffset := 0, bound := 16,
      canRead := e.canRead, canWrite := e.canWrite, calleeName := e.calleeName,
      board := ScalarBoard m6, view := StateAgrees e.canRead m6 s6,
      imageRead := ∀ q, Within c1Base.toNat 22 q → e.canRead q 1 = true,
      placed := RAMWindow c1Base 24 ∧ c1Base.toNat % 4 = 0 ∧
        e.canRead (c1Base + 22#64) 1 = true ∧ e.canRead (c1Base + 23#64) 1 = true ∧
        ∀ i < _root_.Lantern.Models.RISCV64.lantern_get_current_epoch.bytes0.size, s6.mem (c1Base + BitVec.ofNat 64 i) = _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.linkedByte hi3 lo3 i,
      execRun := _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.SailDWalk e.canRead 0 }
  have hc1Preset : _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.HasCalleePreset eC1 a.preset := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, hRamWin, rfl, c3Base, hi3, lo3, rfl, hName3, hReach3, rfl,
      hWin3, hAlign3, hCR3, fun q hq => ?_, hs6_code3⟩
    have hp3 := hProps3 q hq
    refine ⟨hp3.1, fun hstk => ?_, fun him => ?_, hp3.2.2.2.2⟩
    · apply hp3.2.1; unfold stack at hstk ⊢; dsimp only [eC1] at hstk
      rw [show (2 : Reg) = 2#5 from rfl] at hstk ⊢
      rw [hs6_sp, hSpSubNat 48 (by omega)] at hstk
      rw [hSb]; omega
    · apply hp3.2.2.2.1; unfold image Within at him; dsimp only [eC1] at him; unfold Within; omega
  have hc1Adm : _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.machine.admissible eC1 s6.mem c1Args := by
    refine ⟨⟨⟨a.preset, hc1Preset⟩, ?_⟩, hc1Preset⟩
    refine {
      board := hb6
      view := ha6'
      placed := ⟨hWin1, hAlign1, hCR1 22 (by omega), hCR1 23 (by omega), hs6_code1⟩
      pc := by dsimp only [eC1]; rw [hs6_pc]; exact (BitVec.add_zero _).symm
      memory := fun _ => rfl
      argCount := by simp [GetCurrentEpoch.argsList]
      argRegs := fun i hi => by
        simp only [GetCurrentEpoch.argsList, List.length_cons, List.length_nil] at hi
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
        · exact hs6_a0
        · change s6.reg (BitVec.ofNat 5 (10 + 1)) = BitVec.ofNat 64 tmp1Addr.toNat
          rw [show BitVec.ofNat 5 (10 + 1) = 11#5 from rfl, BitVec.ofNat_toNat]; exact hs6_a1
      argFit := fun x hx => by
        simp only [GetCurrentEpoch.argsList, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · dsimp only [c1Args] at *
          have hmin : 0 < GetCurrentEpoch.beaconStateMinBytes a.preset := by cases a.preset <;> decide
          unfold Fits at hs_fit; omega
        · exact tmp1Addr.isLt
      spAligned := by
        dsimp only [eC1]; rw [show (2 : Reg) = 2#5 from rfl, hs6_sp, hSpSubNat 48 (by omega)]
        omega
      stackBound := rfl
      stackRAM := by
        dsimp only [eC1, GetCurrentEpoch.spec, GetCurrentEpoch.stackBytes]
        rw [show (2 : Reg) = 2#5 from rfl, hs6_sp, hSpSubNat 48 (by omega)]; constructor <;> omega
      raEven := by
        dsimp only [eC1]; rw [show (1 : Reg) = 1#5 from rfl, hs6_ra]
        exact mod2_of_mod4_even hAlignMain (by have := hWinMain.noWrap; unfold Fits at this; omega) (by decide)
      stackApart := fun q hst => by
        have hst' : stack e q := by
          unfold stack at hst ⊢; dsimp only [eC1] at hst
          rw [show (2 : Reg) = 2#5 from rfl] at hst ⊢
          rw [hs6_sp, hSpSubNat 48 (by omega)] at hst
          rw [hSb]; omega
        refine ⟨fun him => (hProps1 q (by unfold image Within at him; dsimp only [eC1] at him; unfold Within; omega)).2.1 hst',
          (hadm.stackApart q hst').2.1, fun hw => ?_⟩
        unfold stack at hst; dsimp only [eC1] at hst
        rw [show (2 : Reg) = 2#5 from rfl, hs6_sp, hSpSubNat 48 (by omega)] at hst
        change Within tmp1Addr.toNat 8 q at hw; unfold Within at hw
        have : tmp1Addr.toNat = (e.cpu.reg 2#5).toNat - 40 := hSpSubNat 40 (by omega)
        omega
      dataApart := fun q hw him =>
        hStkDisjC1 40 (by omega) (by omega) q hw (by unfold image Within at him; dsimp only [eC1] at him; unfold Within; omega)
      stackPerm := fun q hst => by
        have hst' : stack e q := by
          unfold stack at hst ⊢; dsimp only [eC1] at hst
          rw [show (2 : Reg) = 2#5 from rfl] at hst ⊢
          rw [hs6_sp, hSpSubNat 48 (by omega)] at hst
          rw [hSb]; omega
        exact hadm.stackPerm q hst'
      readPerm := fun q hr => hadm.readPerm q hr
      writePerm := fun q hw => by
        change Within tmp1Addr.toNat 8 q at hw
        exact hadm.stackPerm q (hStkWithin 40 (by omega) (by omega) q hw)
      imageRead := fun q him => hCR1 (q.toNat - c1Base.toNat) (by unfold Within at him; omega) |> fun h => by
        have heq : c1Base + BitVec.ofNat 64 (q.toNat - c1Base.toNat) = q := by
          apply BitVec.eq_of_toNat_eq; have := hWin1.noWrap; unfold Within at him
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        exact heq ▸ h }
  obtain ⟨_, hForallC1⟩ := _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.equal eC1 s6.mem c1Args hc1Ent hc1Adm
  have h48_min : 56 ≤ GetCurrentEpoch.beaconStateMinBytes a.preset := by cases a.preset <;> decide
  have hlt_48 : a.state + 48 + 8 ≤ 2 ^ 64 := by unfold Fits at hs_fit; omega
  have h_a48 : (s6.reg 10#5 + 48#64).toNat = a.state + 48 := by
    have hst : (BitVec.ofNat 64 a.state).toNat = a.state := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [hs6_a0, BitVec.toNat_add, hst, show (48#64 : Addr).toNat = 48 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hSlotWin : RAMWindow (s6.reg 10#5 + 48#64) 8 := by
    have hr0 := hRamWin _ (hadm.readPerm (s6.reg 10#5 + 48#64) (by
      change Within a.state (GetCurrentEpoch.beaconStateMinBytes a.preset) _
      unfold Within; rw [h_a48]; omega))
    have hr7 := hRamWin _ (hadm.readPerm (BitVec.ofNat 64 (a.state + 55)) (by
      change Within a.state (GetCurrentEpoch.beaconStateMinBytes a.preset) _
      unfold Within; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega))
    unfold RAMWindow at hr0 hr7 ⊢
    rw [h_a48] at hr0 ⊢
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hr7
    exact ⟨hr0.1, by omega⟩
  have hSlotAlign : (s6.reg 10#5 + 48#64).toNat % 8 = 0 := by rw [h_a48]; omega
  have hSlotCR : canReadSpan e.canRead (s6.reg 10#5 + 48#64) 8 = true := by
    apply canReadSpan_of_forall; intro j hj
    apply hadm.readPerm; change Within a.state (GetCurrentEpoch.beaconStateMinBytes a.preset) _
    unfold Within
    rw [BitVec.toNat_add, h_a48, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have hTmp1DisjC : ∀ addr, Within tmp1Addr.toNat 8 addr → ¬Within c1Base.toNat 24 addr ∧ ¬Within c3Base.toNat 10 addr :=
    fun addr ha => ⟨hStkDisjC1 40 (by omega) (by omega) addr ha, hStkDisjC3 40 (by omega) (by omega) addr ha⟩
  have hTmp1DisjSp : ∀ addr, Within tmp1Addr.toNat 8 addr → ¬Within (s6.reg 2#5 - 16#64).toNat 8 addr := by
    intro addr ha1 ha2; unfold Within at ha1 ha2
    have : tmp1Addr.toNat = (e.cpu.reg 2#5).toNat - 40 := hSpSubNat 40 (by omega)
    have : (s6.reg 2#5 - 16#64).toNat = (e.cpu.reg 2#5).toNat - 64 := by
      rw [hs6_sp, BitVec.sub_sub, show (48#64 + 16#64 : BitVec 64) = 64#64 from rfl, hSpSubNat 64 (by omega)]
    omega
  have hSp1DisjC : ∀ addr, Within (s6.reg 2#5 - 16#64).toNat 8 addr → ¬Within c1Base.toNat 24 addr ∧ ¬Within c3Base.toNat 10 addr := by
    intro addr ha
    have hstk : stack e addr := by
      unfold Within at ha; unfold stack; rw [show (2 : Reg) = 2#5 from rfl, hSb]
      have : (s6.reg 2#5 - 16#64).toNat = (e.cpu.reg 2#5).toNat - 64 := by
        rw [hs6_sp, BitVec.sub_sub, show (48#64 + 16#64 : BitVec 64) = 64#64 from rfl, hSpSubNat 64 (by omega)]
      omega
    exact ⟨fun h => (hProps1 addr h).2.1 hstk, fun h => (hProps3 addr h).2.1 hstk⟩
  have hSp1Win_c1 : RAMWindow (s6.reg 2#5 - 16#64) 8 := by
    rw [hs6_sp, BitVec.sub_sub, show (48#64 + 16#64 : BitVec 64) = 64#64 from rfl]; exact hStkWin 64 (by omega) (by omega)
  have hSp1Align_c1 : (s6.reg 2#5 - 16#64).toNat % 8 = 0 := by
    rw [hs6_sp, BitVec.sub_sub, show (48#64 + 16#64 : BitVec 64) = 64#64 from rfl]; exact hStkAlign 64 (by omega) (by omega) (by decide)
  have hSp1CR_c1 : canReadSpan e.canRead (s6.reg 2#5 - 16#64) 8 = true := by
    rw [hs6_sp, BitVec.sub_sub, show (48#64 + 16#64 : BitVec 64) = 64#64 from rfl]; exact hStkCR 64 (by omega) (by omega)
  have hOutWin_c1 : RAMWindow (s6.reg 11#5) 8 := by rw [hs6_a1]; exact hStkWin 40 (by omega) (by omega)
  have hOutAlign_c1 : (s6.reg 11#5).toNat % 8 = 0 := by rw [hs6_a1]; exact hStkAlign 40 (by omega) (by omega) (by decide)
  have hOutCR_c1 : canReadSpan e.canRead (s6.reg 11#5) 8 = true := by rw [hs6_a1]; exact hStkCR 40 (by omega) (by omega)
  have hRa_c1_2 : (e.base + 16#64).toNat % 2 = 0 :=
    mod2_of_mod4_even hAlignMain (by have := hWinMain.noWrap; unfold Fits at this; omega) (by decide)
  obtain ⟨fc1Sail, fc1Cpu, evsC1, hwC1_c1, hLift1, hb_fc1, ha_fc1, hPc_fc1, hSp_fc1, hLenC1, hTgtC1, hSpC1, hRdC1, hWrC1⟩ :=
    c1_run m6 s6 a.preset c1Base c3Base hi3 lo3 (e.base + 16#64) hb6 ha6'
      hWin1 hAlign1 hCR1 hs6_code1 hWin3 hAlign3 hCR3 hs6_code3 hReach3 hs6_pc hs6_ra hRa_c1_2
      hSp1Win_c1 hSp1Align_c1 hSp1CR_c1 hSp1DisjC hSlotWin hSlotAlign hSlotCR
      hOutWin_c1 hOutAlign_c1 hOutCR_c1 (by rw [hs6_a1]; exact hTmp1DisjC) (by rw [hs6_a1]; exact hTmp1DisjSp)
  obtain ⟨hGC1, hRetC1⟩ := hForallC1 ⟨fc1Sail, fc1Cpu⟩ (project eC1 fc1Cpu evsC1) ⟨evsC1, hwC1_c1, rfl⟩
  have hfc1_tmp1 : u64At fc1Cpu.mem tmp1Addr.toNat = GetCurrentEpoch.ref a.preset m a.state := by
    have hr := hGC1.result.2.2
    change u64At fc1Cpu.mem tmp1Addr.toNat = GetCurrentEpoch.ref a.preset s6.mem a.state at hr
    rw [hr]
    have hs6_state : ∀ q, Within a.state (GetCurrentEpoch.beaconStateMinBytes a.preset) q → s6.mem q = m q := fun q hq =>
      hs6_out q fun hst => (hadm.stackApart q hst).2.1 hq
    have h48 : 56 ≤ GetCurrentEpoch.beaconStateMinBytes a.preset := by cases a.preset <;> decide
    have h_eq : u64At s6.mem (a.state + 48) = u64At m (a.state + 48) :=
      u64At_of_sameBytes s6.mem m (a.state + 48) fun k hk => hs6_state _ (by
        change Within a.state (GetCurrentEpoch.beaconStateMinBytes a.preset) _
        unfold Within; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hs_fit; omega)]; omega)
    rw [GetCurrentEpoch.ref_eq_shift, GetCurrentEpoch.ref_eq_shift]
    change (u64At s6.mem (a.state + 48)) >>> _ = (u64At m (a.state + 48)) >>> _
    rw [h_eq]
  have hfc1_sp : fc1Cpu.reg 2#5 = e.cpu.reg 2#5 - 48#64 := by rw [hSp_fc1, hs6_sp]
  have hfc1_out : ∀ q, ¬Within tmp1Addr.toNat 8 q → ¬stack eC1 q → fc1Cpu.mem q = s6.mem q := fun q hnw hns =>
    hGC1.unchanged q hnw (fun h => h) hns
  have hfc1_main : ∀ i < 40, fc1Cpu.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i := fun i hi => by
    have himg : image e (e.base + BitVec.ofNat 64 i) := by
      unfold image Within; rw [hText, hBytesSz]; have := hWinMain.noWrap
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    have hnw : ¬Within tmp1Addr.toNat 8 (e.base + BitVec.ofNat 64 i) := fun hw =>
      hStkDisjImg 40 (by omega) (by omega) _ hw himg
    have hns : ¬stack eC1 (e.base + BitVec.ofNat 64 i) := fun hst => by
      apply (hadm.stackApart _ _).1 himg
      unfold stack at hst ⊢; dsimp only [eC1] at hst
      rw [show (2 : Reg) = 2#5 from rfl] at hst ⊢
      rw [hs6_sp, hSpSubNat 48 (by omega)] at hst; rw [hSb]; omega
    rw [hfc1_out _ hnw hns]; exact hs6_main i hi
  have hfc1_code2 : ∀ i < 20, fc1Cpu.mem (c2Base + BitVec.ofNat 64 i) = _root_.Lantern.RISCV64.lantern_saturating_sub.linkedByte i := fun i hi => by
    have hc2 : Within c2Base.toNat 20 (c2Base + BitVec.ofNat 64 i) := by
      unfold Within; have := hWin2.noWrap
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    have hnstk : ¬stack e (c2Base + BitVec.ofNat 64 i) := (hProps2 _ hc2).2.1
    have hnw : ¬Within tmp1Addr.toNat 8 (c2Base + BitVec.ofNat 64 i) := fun hw =>
      hnstk (hStkWithin 40 (by omega) (by omega) _ hw)
    have hns : ¬stack eC1 (c2Base + BitVec.ofNat 64 i) := fun hst => by
      apply hnstk; unfold stack at hst ⊢; dsimp only [eC1] at hst
      rw [show (2 : Reg) = 2#5 from rfl] at hst ⊢
      rw [hs6_sp, hSpSubNat 48 (by omega)] at hst; rw [hSb]; omega
    rw [hfc1_out _ hnw hns]; exact hs6_code2 i hi
  -- Step p6: +0x10 c.li t0, 1
  obtain ⟨s7, hs7_val⟩ : ∃ s7, s7 = cpuStep fc1Cpu pInst6 := ⟨_, rfl⟩
  obtain ⟨m7, hm7, hb7, ha7⟩ := step_rvc_gpr fc1Sail fc1Cpu hb_fc1 ha_fc1 e.base 40 (linkedByte hi1 lo1 hi2 lo2)
    16 (by omega) hWinMain hAlignMain (by decide)
    (by rw [hPc_fc1]; exact hMainSpan 16 2 (by decide))
    (fun _ => by rw [hPc_fc1]; exact hMainSpan 16 4 (by decide))
    hfc1_main hPc_fc1 0x4285#16 (by simp [linkedByte]; decide) (by decide)
    pInst6 (.Make_instruction_I (.ITYPE (1#12, .Regidx 0#5, .Regidx 5#5, .ADDI)))
    5#5 1#64 (dec_p6 fc1Sail hb_fc1) (by dsimp only [executeSupported, executeScalar, pInst6]; rfl)
    (by
      have he := exec_ITYPE (setNextPC fc1Sail (cpuAdvance fc1Cpu 2).pc) fc1Cpu (ha_fc1.regs.next _) 1#12 0#5 5#5 .ADDI
      dsimp only at he; rw [show fc1Cpu.reg 0#5 = 0#64 from by simp [CPU.reg], BitVec.zero_add] at he
      simpa only [show (1#12 : BitVec 12).signExtend 64 = 1#64 from rfl] using he)
  have hs7_def : s7 = cpuPut (cpuAdvance fc1Cpu 2) 5#5 1#64 := by rw [hs7_val]; exact cpuStep_p6 fc1Cpu
  have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 18 := by
    rw [hs7_def]; dsimp only [cpuPut, writeRegCpu, cpuAdvance]; rw [hPc_fc1, BitVec.add_assoc]; rfl
  have hs7_sp : s7.reg 2#5 = e.cpu.reg 2#5 - 48#64 := by
    rw [hs7_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hfc1_sp]
  have hs7_t0 : s7.reg 5#5 = 1#64 := by
    rw [hs7_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide)]
  have hs7_mem : s7.mem = fc1Cpu.mem := by rw [hs7_def]; rfl
  have ha7' : StateAgrees e.canRead m7 s7 := hs7_def.symm ▸ ha7
  -- Step p7: +0x12 c.sdsp t0, 16(sp) -> writes tmp2Addr
  obtain ⟨s8, hs8_val⟩ : ∃ s8, s8 = cpuStep s7 pInst7 := ⟨_, rfl⟩
  have hWinS_p7 : RAMWindow (s7.reg 2#5 + (16#12 : BitVec 12).signExtend 64) 8 := by
    rw [hs7_sp, show (16#12 : BitVec 12).signExtend 64 = 16#64 from rfl, h48_add16]; exact hStkWin 32 (by omega) (by omega)
  have hAlignS_p7 : (s7.reg 2#5 + (16#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [hs7_sp, show (16#12 : BitVec 12).signExtend 64 = 16#64 from rfl, h48_add16]; exact hStkAlign 32 (by omega) (by omega) (by decide)
  obtain ⟨m8, hm8, hb8, ha8⟩ := step_rvc_store8 m7 s7 hb7 ha7' e.base 40 (linkedByte hi1 lo1 hi2 lo2)
    18 (by omega) hWinMain hAlignMain (by decide)
    (by rw [hs7_pc]; exact hMainSpan 18 2 (by decide))
    (fun h => by
      rw [hs7_pc] at h
      have hf := is_aligned4_false_of_mod4_eq2
        (mod4_eq2_of_base hAlignMain (off := 18) (by have := hWinMain.noWrap; unfold Fits at this; omega) (by decide))
      rw [h] at hf; cases hf)
    (fun i hi => hs7_mem ▸ hfc1_main i hi) hs7_pc 0xe816#16 (by simp [linkedByte]; decide) (by decide)
    pInst7 5#5 2#5 16#12 (dec_p7 m7 hb7) (by dsimp only [executeSupported, executeScalar, pInst7]; rfl) hWinS_p7 hAlignS_p7
  have hs8_def : s8 = { cpuAdvance s7 2 with mem := memWrite64 s7.mem (s7.reg 2#5 + 16#64) (s7.reg 5#5) } := by
    rw [hs8_val]; exact cpuStep_p7 s7
  have ha8' : StateAgrees e.canRead m8 s8 := by
    rw [hs8_def]; simpa only [show (16#12 : BitVec 12).signExtend 64 = 16#64 from rfl] using ha8
  have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 20 := by
    rw [hs8_def]; dsimp only [cpuAdvance]; rw [hs7_pc, BitVec.add_assoc]; rfl
  have hs8_sp : s8.reg 2#5 = e.cpu.reg 2#5 - 48#64 := by
    change s8.regs 2#5 = e.cpu.reg 2#5 - 48#64; rw [hs8_def]; exact hs7_sp
  have hs8_mem_eq : s8.mem = memWrite64 fc1Cpu.mem tmp2Addr 1#64 := by
    rw [hs8_def]; dsimp only [cpuAdvance]; rw [hs7_sp, hs7_t0, h48_add16, hs7_mem]
  have hs8_main : ∀ i < 40, s8.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i := fun i hi => by
    rw [hs8_mem_eq, memWrite64_outside _ _ _ (hStkWin 32 (by omega) (by omega)).noWrap]
    · exact hfc1_main i hi
    · intro hw; exact hStkDisjImg 32 (by omega) (by omega) _ hw (by
        unfold image Within; rw [hText, hBytesSz]; have := hWinMain.noWrap
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega)
  have hs8_code2 : ∀ i < 20, s8.mem (c2Base + BitVec.ofNat 64 i) = _root_.Lantern.RISCV64.lantern_saturating_sub.linkedByte i := fun i hi => by
    rw [hs8_mem_eq, memWrite64_outside _ _ _ (hStkWin 32 (by omega) (by omega)).noWrap]
    · exact hfc1_code2 i hi
    · intro hw; exact hStkDisjC2 32 (by omega) (by omega) _ hw (by
        unfold Within; have := hWin2.noWrap
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega)
  -- Step p8: +0x14 c.addi4spn a0, sp, 8 -> a0 = tmp1Addr
  obtain ⟨s9, hs9_val⟩ : ∃ s9, s9 = cpuStep s8 pInst8 := ⟨_, rfl⟩
  obtain ⟨m9, hm9, hb9, ha9⟩ := step_rvc_gpr m8 s8 hb8 ha8' e.base 40 (linkedByte hi1 lo1 hi2 lo2)
    20 (by omega) hWinMain hAlignMain (by decide)
    (by rw [hs8_pc]; exact hMainSpan 20 2 (by decide))
    (fun _ => by rw [hs8_pc]; exact hMainSpan 20 4 (by decide))
    hs8_main hs8_pc 0x0028#16 (by simp [linkedByte]; decide) (by decide)
    pInst8 (.Make_instruction_I (.ITYPE (8#12, .Regidx 2#5, .Regidx 10#5, .ADDI)))
    10#5 (s8.reg 2#5 + 8#64)
    (dec_p8 m8 hb8) (by dsimp only [executeSupported, executeScalar, pInst8]; rfl)
    (by simpa only [show (8#12 : BitVec 12).signExtend 64 = 8#64 from rfl] using
      exec_ITYPE (setNextPC m8 (cpuAdvance s8 2).pc) s8 (ha8'.regs.next _) 8#12 2#5 10#5 .ADDI)
  have hs9_def : s9 = cpuPut (cpuAdvance s8 2) 10#5 (s8.reg 2#5 + 8#64) := by rw [hs9_val]; exact cpuStep_p8 s8
  have hs9_pc : s9.pc = e.base + BitVec.ofNat 64 22 := by
    rw [hs9_def]; dsimp only [cpuPut, writeRegCpu, cpuAdvance]; rw [hs8_pc, BitVec.add_assoc]; rfl
  have hs9_sp : s9.reg 2#5 = e.cpu.reg 2#5 - 48#64 := by
    rw [hs9_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs8_sp]
  have hs9_a0 : s9.reg 10#5 = tmp1Addr := by
    rw [hs9_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide), hs8_sp, h48_add8]
  have hs9_mem : s9.mem = s8.mem := by rw [hs9_def]; rfl
  have ha9' : StateAgrees e.canRead m9 s9 := hs9_def.symm ▸ ha9
  -- Step p9: +0x16 c.addi4spn a1, sp, 16 -> a1 = tmp2Addr
  obtain ⟨s10, hs10_val⟩ : ∃ s10, s10 = cpuStep s9 pInst9 := ⟨_, rfl⟩
  obtain ⟨m10, hm10, hb10, ha10⟩ := step_rvc_gpr m9 s9 hb9 ha9' e.base 40 (linkedByte hi1 lo1 hi2 lo2)
    22 (by omega) hWinMain hAlignMain (by decide)
    (by rw [hs9_pc]; exact hMainSpan 22 2 (by decide))
    (fun h => by
      rw [hs9_pc] at h
      have hf := is_aligned4_false_of_mod4_eq2
        (mod4_eq2_of_base hAlignMain (off := 22) (by have := hWinMain.noWrap; unfold Fits at this; omega) (by decide))
      rw [h] at hf; cases hf)
    (fun i hi => hs9_mem ▸ hs8_main i hi) hs9_pc 0x080c#16 (by simp [linkedByte]; decide) (by decide)
    pInst9 (.Make_instruction_I (.ITYPE (16#12, .Regidx 2#5, .Regidx 11#5, .ADDI)))
    11#5 (s9.reg 2#5 + 16#64)
    (dec_p9 m9 hb9) (by dsimp only [executeSupported, executeScalar, pInst9]; rfl)
    (by simpa only [show (16#12 : BitVec 12).signExtend 64 = 16#64 from rfl] using
      exec_ITYPE (setNextPC m9 (cpuAdvance s9 2).pc) s9 (ha9'.regs.next _) 16#12 2#5 11#5 .ADDI)
  have hs10_def : s10 = cpuPut (cpuAdvance s9 2) 11#5 (s9.reg 2#5 + 16#64) := by rw [hs10_val]; exact cpuStep_p9 s9
  have hs10_pc : s10.pc = e.base + BitVec.ofNat 64 24 := by
    rw [hs10_def]; dsimp only [cpuPut, writeRegCpu, cpuAdvance]; rw [hs9_pc, BitVec.add_assoc]; rfl
  have hs10_sp : s10.reg 2#5 = e.cpu.reg 2#5 - 48#64 := by
    rw [hs10_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs9_sp]
  have hs10_a0 : s10.reg 10#5 = tmp1Addr := by
    rw [hs10_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs9_a0]
  have hs10_a1 : s10.reg 11#5 = tmp2Addr := by
    rw [hs10_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide), hs9_sp, h48_add16]
  have hs10_mem : s10.mem = s8.mem := by rw [hs10_def]; exact hs9_mem
  have ha10' : StateAgrees e.canRead m10 s10 := hs10_def.symm ▸ ha10
  -- Step p10: +0x18 c.ldsp a2, 0(sp) -> a2 = BitVec.ofNat 64 a.out
  obtain ⟨s11, hs11_val⟩ : ∃ s11, s11 = cpuStep s10 pInst10 := ⟨_, rfl⟩
  have hWinL_p10 : RAMWindow (s10.reg 2#5 + (0#12 : BitVec 12).signExtend 64) 8 := by
    rw [hs10_sp, show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]; exact hStkWin 48 (by omega) (by omega)
  have hAlignL_p10 : (s10.reg 2#5 + (0#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [hs10_sp, show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]; exact hStkAlign 48 (by omega) (by omega) (by decide)
  have hCanL_p10 : canReadSpan e.canRead (s10.reg 2#5 + (0#12 : BitVec 12).signExtend 64) 8 = true := by
    rw [hs10_sp, show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]; exact hStkCR 48 (by omega) (by omega)
  obtain ⟨m11, hm11, hb11, ha11⟩ := step_rvc_load8 m10 s10 hb10 ha10' e.base 40 (linkedByte hi1 lo1 hi2 lo2)
    24 (by omega) hWinMain hAlignMain (by decide)
    (by rw [hs10_pc]; exact hMainSpan 24 2 (by decide))
    (fun _ => by rw [hs10_pc]; exact hMainSpan 24 4 (by decide))
    (fun i hi => hs10_mem ▸ hs8_main i hi) hs10_pc 0x6602#16 (by simp [linkedByte]; decide) (by decide)
    pInst10 2#5 12#5 0#12 (dec_p10 m10 hb10) (by dsimp only [executeSupported, executeScalar, pInst10]; rfl)
    hWinL_p10 hAlignL_p10 hCanL_p10
  have hs11_def : s11 = cpuPut (cpuAdvance s10 2) 12#5 (read64Mem s10.mem (s10.reg 2#5)) := by rw [hs11_val]; exact cpuStep_p10 s10
  have ha11' : StateAgrees e.canRead m11 s11 := by
    rw [hs11_def]; simpa only [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero] using ha11
  have hs11_pc : s11.pc = e.base + BitVec.ofNat 64 26 := by
    rw [hs11_def]; dsimp only [cpuPut, writeRegCpu, cpuAdvance]; rw [hs10_pc, BitVec.add_assoc]; rfl
  have hs11_sp : s11.reg 2#5 = e.cpu.reg 2#5 - 48#64 := by
    rw [hs11_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs10_sp]
  have hs11_a0 : s11.reg 10#5 = tmp1Addr := by
    rw [hs11_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs10_a0]
  have hs11_a1 : s11.reg 11#5 = tmp2Addr := by
    rw [hs11_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs10_a1]
  have hs11_a2 : s11.reg 12#5 = BitVec.ofNat 64 a.out := by
    rw [hs11_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide), hs10_sp, hs10_mem]
    have hsp48_disj : ∀ q, Within (e.cpu.reg 2#5 - 48#64).toNat 8 q →
        ¬Within tmp2Addr.toNat 8 q ∧ ¬Within tmp1Addr.toNat 8 q ∧ ¬stack eC1 q := fun q hq => by
      unfold Within at hq ⊢; unfold stack; dsimp only [eC1]
      rw [hSpSubNat 48 (by omega)] at hq
      have : tmp2Addr.toNat = (e.cpu.reg 2#5).toNat - 32 := hSpSubNat 32 (by omega)
      have : tmp1Addr.toNat = (e.cpu.reg 2#5).toNat - 40 := hSpSubNat 40 (by omega)
      have : (s6.reg 2).toNat = (e.cpu.reg 2#5).toNat - 48 := by
        rw [show (2 : Reg) = 2#5 from rfl, hs6_sp, hSpSubNat 48 (by omega)]
      omega
    have hsp_eq : ∀ j < 8, s8.mem (e.cpu.reg 2#5 - 48#64 + BitVec.ofNat 64 j) =
        s3.mem (e.cpu.reg 2#5 - 48#64 + BitVec.ofNat 64 j) := fun j hj => by
      have hw : Within (e.cpu.reg 2#5 - 48#64).toNat 8 (e.cpu.reg 2#5 - 48#64 + BitVec.ofNat 64 j) := by
        unfold Within; rw [addr_add_toNat_8 (hStkWin 48 (by omega) (by omega)).noWrap j hj]; omega
      have hd := hsp48_disj _ hw
      rw [hs8_mem_eq, memWrite64_outside _ _ _ (hStkWin 32 (by omega) (by omega)).noWrap _ hd.1,
        hfc1_out _ hd.2.1 hd.2.2, hs6_mem]
    have h0 := hsp_eq 0 (by omega); simp only [BitVec.add_zero] at h0
    simp only [read64Mem, h0, hsp_eq 1 (by omega), hsp_eq 2 (by omega), hsp_eq 3 (by omega),
      hsp_eq 4 (by omega), hsp_eq 5 (by omega), hsp_eq 6 (by omega), hsp_eq 7 (by omega)]
    rw [hs3_mem_eq]
    exact read64Mem_memWrite64_self s2.mem (e.cpu.reg 2#5 - 48#64) (BitVec.ofNat 64 a.out) (hStkWin 48 (by omega) (by omega)).noWrap
  have hs11_mem : s11.mem = s8.mem := by rw [hs11_def]; exact hs10_mem
  -- Step p11: +0x1a auipc ra, hi2
  obtain ⟨s12, hs12_val⟩ : ∃ s12, s12 = cpuStep s11 (pInst11 hi2) := ⟨_, rfl⟩
  obtain ⟨m12, hm12, hb12, ha12⟩ := step_base_auipc m11 s11 hb11 ha11' e.base 40 (linkedByte hi1 lo1 hi2 lo2)
    26 (by omega) hWinMain hAlignMain (by decide)
    (fun h => by
      rw [hs11_pc] at h
      have hf := is_aligned4_false_of_mod4_eq2
        (mod4_eq2_of_base hAlignMain (off := 26) (by have := hWinMain.noWrap; unfold Fits at this; omega) (by decide))
      rw [h] at hf; cases hf)
    (fun _ => by rw [hs11_pc]; exact hMainSpan 26 2 (by decide))
    (fun _ => by rw [hs11_pc, BitVec.add_assoc]; exact hMainSpan 28 2 (by decide))
    (fun i hi => hs11_mem ▸ hs8_main i hi) hs11_pc hi2
    (by simp [linkedByte, auipcWord]) (by simp [linkedByte, auipcWord]) (by simp [linkedByte, auipcWord]) (by simp [linkedByte, auipcWord])
  have hs12_def : s12 = cpuPut (cpuAdvance s11 4) 1#5 (s11.pc + (hi2 +++ 0#12).signExtend 64) := by
    rw [hs12_val]; exact cpuStep_p4 s11 hi2
  have hs12_pc : s12.pc = e.base + BitVec.ofNat 64 30 := by
    rw [hs12_def]; dsimp only [cpuPut, writeRegCpu, cpuAdvance]; rw [hs11_pc, BitVec.add_assoc]; rfl
  have hs12_ra : s12.reg 1#5 = e.base + 26#64 + (hi2.signExtend 64 <<< 12) := by
    rw [hs12_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide), hs11_pc, signExtend_auipc_shift hi2]
  have hs12_sp : s12.reg 2#5 = e.cpu.reg 2#5 - 48#64 := by
    rw [hs12_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs11_sp]
  have hs12_a0 : s12.reg 10#5 = tmp1Addr := by
    rw [hs12_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs11_a0]
  have hs12_a1 : s12.reg 11#5 = tmp2Addr := by
    rw [hs12_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs11_a1]
  have hs12_a2 : s12.reg 12#5 = BitVec.ofNat 64 a.out := by
    rw [hs12_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs11_a2]
  have hs12_mem : s12.mem = s8.mem := by rw [hs12_def]; exact hs11_mem
  have ha12' : StateAgrees e.canRead m12 s12 := hs12_def.symm ▸ ha12
  -- Step p12: +0x1e jalr ra, lo2(ra) -> calls c2Base, ra = e.base + 34#64
  obtain ⟨s13, hs13_val⟩ : ∃ s13, s13 = cpuStep s12 (pInst12 lo2) := ⟨_, rfl⟩
  have hTgt2 : s12.reg 1#5 + lo2.signExtend 64 = c2Base := by rw [hs12_ra]; exact hReach2
  have hTgt2_2 : (s12.reg 1#5 + lo2.signExtend 64).toNat % 2 = 0 := by rw [hTgt2]; omega
  obtain ⟨m13, hm13, hb13, ha13⟩ := step_base_jalr m12 s12 hb12 ha12' e.base 40 (linkedByte hi1 lo1 hi2 lo2)
    30 (by omega) hWinMain hAlignMain (by decide)
    (fun h => by
      rw [hs12_pc] at h
      have hf := is_aligned4_false_of_mod4_eq2
        (mod4_eq2_of_base hAlignMain (off := 30) (by have := hWinMain.noWrap; unfold Fits at this; omega) (by decide))
      rw [h] at hf; cases hf)
    (fun _ => by rw [hs12_pc]; exact hMainSpan 30 2 (by decide))
    (fun _ => by rw [hs12_pc, BitVec.add_assoc]; exact hMainSpan 32 2 (by decide))
    (fun i hi => hs12_mem ▸ hs8_main i hi) hs12_pc lo2
    (by simp [linkedByte, jalrWord]) (by simp [linkedByte, jalrWord]) (by simp [linkedByte, jalrWord]) (by simp [linkedByte, jalrWord]) hTgt2_2
  have hs13_def : s13 = { cpuPut s12 1#5 (cpuAdvance s12 4).pc with
      pc := Sail.BitVec.update (s12.reg 1#5 + lo2.signExtend 64) 0 0#1 } := by
    rw [hs13_val]; exact cpuStep_p5 s12 lo2
  have ha13' : StateAgrees e.canRead m13 s13 := by
    have heq : { cpuPut s12 1#5 (cpuAdvance s12 4).pc with pc := s12.reg 1#5 + lo2.signExtend 64 } = s13 := by
      rw [hs13_def, sail_update_even _ hTgt2_2]
    exact heq ▸ ha13
  have hs13_pc : s13.pc = c2Base := by rw [hs13_def]; dsimp only; rw [sail_update_even _ hTgt2_2, hTgt2]
  have hs13_ra : s13.reg 1#5 = e.base + BitVec.ofNat 64 34 := by
    rw [hs13_def, cpu_with_pc_reg, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide)]
    dsimp only [cpuAdvance]; rw [hs12_pc, BitVec.add_assoc]; rfl
  have hs13_sp : s13.reg 2#5 = e.cpu.reg 2#5 - 48#64 := by
    rw [hs13_def, cpu_with_pc_reg, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), hs12_sp]
  have hs13_a0 : s13.reg 10#5 = tmp1Addr := by
    rw [hs13_def, cpu_with_pc_reg, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), hs12_a0]
  have hs13_a1 : s13.reg 11#5 = tmp2Addr := by
    rw [hs13_def, cpu_with_pc_reg, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), hs12_a1]
  have hs13_a2 : s13.reg 12#5 = BitVec.ofNat 64 a.out := by
    rw [hs13_def, cpu_with_pc_reg, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), hs12_a2]
  have hs13_mem : s13.mem = s8.mem := by rw [hs13_def]; exact hs12_mem
  -- Execute Callee 2 via `c2_run` AND compose `_root_.Lantern.RISCV64.lantern_saturating_sub.equal`
  have hs13_code2 : ∀ i < 20, s13.mem (c2Base + BitVec.ofNat 64 i) = _root_.Lantern.RISCV64.lantern_saturating_sub.linkedByte i := fun i hi =>
    hs13_mem ▸ hs8_code2 i hi
  have hc2_notIn : ¬Within c2Base.toNat 20 (e.base + BitVec.ofNat 64 34) := fun hw => by
    apply (hProps2 _ hw).2.2.1; unfold image Within; rw [hText, hBytesSz]; have := hWinMain.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hOutWin_c2 : RAMWindow (s13.reg 12#5) 8 := by
    rw [hs13_a2]
    have hr0 := hRamWin _ (hadm.writePerm (BitVec.ofNat 64 a.out) (by
      change Within a.out 8 _; unfold Within; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at ho_fit; omega)]; omega)).1
    have hr7 := hRamWin _ (hadm.writePerm (BitVec.ofNat 64 (a.out + 7)) (by
      change Within a.out 8 _; unfold Within; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at ho_fit; omega)]; omega)).1
    unfold RAMWindow at hr0 hr7 ⊢
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at ho_fit; omega)] at hr0 hr7
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at ho_fit; omega)]
    exact ⟨hr0.1, by omega⟩
  have ho_lt : a.out < 2 ^ 64 := by unfold Fits at ho_fit; omega
  have hOutAlign_c2 : (s13.reg 12#5).toNat % 8 = 0 := by
    rw [hs13_a2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ho_lt]; exact ho_al
  have hOutPerm_c2 : ∀ j < 8, e.canRead (s13.reg 12#5 + BitVec.ofNat 64 j) 1 = true ∧
      e.canWrite (s13.reg 12#5 + BitVec.ofNat 64 j) 1 = true := fun j hj => by
    have hj_lt : j < 2 ^ 64 := by omega
    have ho_bv : (BitVec.ofNat 64 a.out).toNat = a.out := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ho_lt]
    have hj_bv : (BitVec.ofNat 64 j).toNat = j := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hj_lt]
    rw [hs13_a2]; apply hadm.writePerm; change Within a.out 8 _
    unfold Within; rw [BitVec.toNat_add, ho_bv, hj_bv, Nat.mod_eq_of_lt (by unfold Fits at ho_fit; omega)]; omega
  let c2Args : SaturatingSub.Args := ⟨tmp1Addr.toNat, tmp2Addr.toNat, a.out⟩
  have hc2_apart12 : Apart tmp1Addr.toNat 8 tmp2Addr.toNat 8 := by
    left
    have h1 : tmp1Addr.toNat = (e.cpu.reg 2#5).toNat - 40 := hSpSubNat 40 (by omega)
    have h2 : tmp2Addr.toNat = (e.cpu.reg 2#5).toNat - 32 := hSpSubNat 32 (by omega)
    omega
  have hc2_apart1O : Apart tmp1Addr.toNat 8 a.out 8 := by
    by_cases h1 : tmp1Addr.toNat + 8 ≤ a.out
    · exact Or.inl h1
    · by_cases h2 : a.out + 8 ≤ tmp1Addr.toNat
      · exact Or.inr h2
      · exfalso
        dsimp only [tmp1Addr] at h1 h2
        let q := BitVec.ofNat 64 (max (e.cpu.reg 2#5 - 40#64).toNat a.out)
        have hq : q.toNat = max (e.cpu.reg 2#5 - 40#64).toNat a.out := by
          have hfit1 := (hStkWin 40 (by omega) (by omega)).noWrap
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at ho_fit; omega)]
        exact (hadm.stackApart q (hStkWithin 40 (by omega) (by omega) q (by unfold Within; rw [hq]; omega))).2.2
          (by change Within a.out 8 q; unfold Within; rw [hq]; omega)
  have hc2_apart2O : Apart tmp2Addr.toNat 8 a.out 8 := by
    by_cases h1 : tmp2Addr.toNat + 8 ≤ a.out
    · exact Or.inl h1
    · by_cases h2 : a.out + 8 ≤ tmp2Addr.toNat
      · exact Or.inr h2
      · exfalso
        dsimp only [tmp2Addr] at h1 h2
        let q := BitVec.ofNat 64 (max (e.cpu.reg 2#5 - 32#64).toNat a.out)
        have hq : q.toNat = max (e.cpu.reg 2#5 - 32#64).toNat a.out := by
          have hfit2 := (hStkWin 32 (by omega) (by omega)).noWrap
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at ho_fit; omega)]
        exact (hadm.stackApart q (hStkWithin 32 (by omega) (by omega) q (by unfold Within; rw [hq]; omega))).2.2
          (by change Within a.out 8 q; unfold Within; rw [hq]; omega)
  have hc2Ent : SaturatingSub.spec.entry s13.mem c2Args :=
    ⟨hStkAlign 40 (by omega) (by omega) (by decide), hStkAlign 32 (by omega) (by omega) (by decide), ho_al,
      (hStkWin 40 (by omega) (by omega)).noWrap, (hStkWin 32 (by omega) (by omega)).noWrap, ho_fit⟩
  let eC2 : Env :=
    { sail := m13, cpu := s13, base := c2Base, textBytes := 20, entryOffset := 0, bound := 0,
      canRead := e.canRead, canWrite := e.canWrite, calleeName := e.calleeName,
      board := _root_.Lantern.RISCV64.lantern_saturating_sub.ScalarBoard m13, view := _root_.Lantern.RISCV64.lantern_saturating_sub.StateAgrees m13 s13 e.canRead,
      imageRead := ∀ i < 20, e.canRead (c2Base + BitVec.ofNat 64 i) 1 = true,
      placed := _root_.Lantern.RISCV64.lantern_saturating_sub.ImagePlaced c2Base s13.mem e.canRead e.canWrite,
      execRun := _root_.Lantern.RISCV64.lantern_saturating_sub.SailExec c2Base (s13.reg 1#5) e.canRead e.canWrite }
  have hc2Adm : _root_.Lantern.RISCV64.lantern_saturating_sub.machine.admissible eC2 s13.mem c2Args := by
    refine ⟨⟨rfl, rfl, rfl, ?_, Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl, ?_⟩, ?_⟩
    · dsimp only [eC2]; rw [show (1 : Reg) = 1#5 from rfl, hs13_ra]; exact hc2_notIn
    · dsimp only [eC2]; rw [show (1 : Reg) = 1#5 from rfl]
    · refine {
        board := to_c2_board hb13
        view := to_c2_agree ha13'
        placed := ⟨hWin2, hAlign2, fun i hi => ⟨hCR2 i hi, by
          have hc2 : Within c2Base.toNat 20 (c2Base + BitVec.ofNat 64 i) := by
            unfold Within; have := hWin2.noWrap
            rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
          exact Bool.eq_false_iff.mpr (hProps2 _ hc2).2.2.2, hs13_code2 i hi⟩, hRamWin⟩
        pc := by dsimp only [eC2]; rw [hs13_pc]; exact (BitVec.add_zero _).symm
        memory := fun _ => rfl
        argCount := by simp [SaturatingSub.argsList]
        argRegs := fun i hi => by
          simp only [SaturatingSub.argsList, List.length_cons, List.length_nil] at hi
          rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
          · change s13.reg (BitVec.ofNat 5 (10 + 0)) = BitVec.ofNat 64 tmp1Addr.toNat
            rw [show BitVec.ofNat 5 (10 + 0) = 10#5 from rfl, BitVec.ofNat_toNat]; exact hs13_a0
          · change s13.reg (BitVec.ofNat 5 (10 + 1)) = BitVec.ofNat 64 tmp2Addr.toNat
            rw [show BitVec.ofNat 5 (10 + 1) = 11#5 from rfl, BitVec.ofNat_toNat]; exact hs13_a1
          · change s13.reg (BitVec.ofNat 5 (10 + 2)) = BitVec.ofNat 64 a.out
            rw [show BitVec.ofNat 5 (10 + 2) = 12#5 from rfl]; exact hs13_a2
        argFit := fun x hx => by
          simp only [SaturatingSub.argsList, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl
          · exact tmp1Addr.isLt
          · exact tmp2Addr.isLt
          · dsimp only [c2Args] at *; unfold Fits at ho_fit; omega
        spAligned := by
          dsimp only [eC2]; rw [show (2 : Reg) = 2#5 from rfl, hs13_sp, hSpSubNat 48 (by omega)]; omega
        stackBound := rfl
        stackRAM := by
          dsimp only [eC2, SaturatingSub.spec, SaturatingSub.stackBound]
          rw [show (2 : Reg) = 2#5 from rfl, hs13_sp, hSpSubNat 48 (by omega)]; constructor <;> omega
        raEven := by
          dsimp only [eC2]; rw [show (1 : Reg) = 1#5 from rfl, hs13_ra]
          exact mod2_of_mod4_even hAlignMain (by have := hWinMain.noWrap; unfold Fits at this; omega) (by decide)
        stackApart := fun q hst => by exfalso; unfold stack at hst; dsimp only [eC2] at hst; omega
        dataApart := fun q hw him => by
          have hw' : e.canWrite q 1 = true := (hadm.writePerm q hw).2
          have him' : ¬e.canWrite q 1 = true := (hProps2 q (by unfold image Within at him; dsimp only [eC2] at him; unfold Within; omega)).2.2.2
          exact him' hw'
        stackPerm := fun q hst => by exfalso; unfold stack at hst; dsimp only [eC2] at hst; omega
        readPerm := fun q hr => by
          rcases hr with hr1 | hr2
          · exact (hadm.stackPerm q (hStkWithin 40 (by omega) (by omega) q hr1)).1
          · exact (hadm.stackPerm q (hStkWithin 32 (by omega) (by omega) q hr2)).1
        writePerm := fun q hw => hadm.writePerm q hw
        imageRead := fun i hi => hCR2 i hi }
  obtain ⟨_, hForallC2⟩ := _root_.Lantern.RISCV64.lantern_saturating_sub.equal eC2 s13.mem c2Args hc2Ent hc2Adm
  have hRa_c2_2 : (e.base + 34#64).toNat % 2 = 0 :=
    mod2_of_mod4_even hAlignMain (by have := hWinMain.noWrap; unfold Fits at this; omega) (by decide)
  obtain ⟨fc2Sail, fc2Cpu, evsC2, hwC2_c2, hLift2, hLenC2, hTgtC2, hSpC2, hRdC2, hWrC2, hb_fc2, ha_fc2, hPc_fc2, hSp_fc2⟩ :=
    c2_run m13 s13 c2Base (e.base + 34#64) hb13 ha13' hWin2 hAlign2 hCR2
      (fun q hq => by
        cases hcw : e.canWrite q 1
        · rfl
        · exact absurd hcw (hProps2 q hq).2.2.2)
      hs13_code2 hs13_pc hs13_ra hRa_c2_2 hc2_notIn
      (by rw [hs13_a0]; exact hStkWin 40 (by omega) (by omega))
      (by rw [hs13_a0]; exact hStkAlign 40 (by omega) (by omega) (by decide))
      (by rw [hs13_a0]; exact hStkCR 40 (by omega) (by omega))
      (by rw [hs13_a1]; exact hStkWin 32 (by omega) (by omega))
      (by rw [hs13_a1]; exact hStkAlign 32 (by omega) (by omega) (by decide))
      (by rw [hs13_a1]; exact hStkCR 32 (by omega) (by omega))
      hOutWin_c2 hOutAlign_c2 hOutPerm_c2
  obtain ⟨hGC2, hRetC2⟩ := hForallC2 ⟨fc2Sail, fc2Cpu⟩ (project eC2 fc2Cpu evsC2)
    ⟨evsC2, by dsimp only [eC2]; rw [hs13_ra]; exact hwC2_c2, rfl⟩
  have hfc2_tmp1 : u64At s13.mem tmp1Addr.toNat = GetCurrentEpoch.ref a.preset m a.state := by
    have hsame : ∀ k < 8, s13.mem (BitVec.ofNat 64 (tmp1Addr.toNat + k)) =
        fc1Cpu.mem (BitVec.ofNat 64 (tmp1Addr.toNat + k)) := fun k hk => by
      have ha : BitVec.ofNat 64 (tmp1Addr.toNat + k) = tmp1Addr + BitVec.ofNat 64 k := by
        apply BitVec.eq_of_toNat_eq; have := (hStkWin 40 (by omega) (by omega)).noWrap
        rw [addr_add_toNat_8 this k hk, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp only [tmp1Addr]; omega)]
      have hdisj : ¬Within tmp2Addr.toNat 8 (tmp1Addr + BitVec.ofNat 64 k) := by
        unfold Within; dsimp only [tmp1Addr, tmp2Addr]
        rw [addr_add_toNat_8 (hStkWin 40 (by omega) (by omega)).noWrap k hk]
        have h40 : (e.cpu.reg 2#5 - 40#64).toNat = (e.cpu.reg 2#5).toNat - 40 := hSpSubNat 40 (by omega)
        have h32 : (e.cpu.reg 2#5 - 32#64).toNat = (e.cpu.reg 2#5).toNat - 32 := hSpSubNat 32 (by omega)
        omega
      rw [ha, hs13_mem, hs8_mem_eq,
        memWrite64_outside _ _ _ (hStkWin 32 (by omega) (by omega)).noWrap _ hdisj]
    rw [u64At_of_sameBytes s13.mem fc1Cpu.mem tmp1Addr.toNat hsame]; exact hfc1_tmp1
  have hfc2_tmp2 : u64At s13.mem tmp2Addr.toNat = 1 := by
    have hsame : ∀ k < 8, s13.mem (BitVec.ofNat 64 (tmp2Addr.toNat + k)) =
        memWrite64 fc1Cpu.mem tmp2Addr 1#64 (BitVec.ofNat 64 (tmp2Addr.toNat + k)) := fun k hk => by
      rw [hs13_mem, hs8_mem_eq]
    rw [u64At_of_sameBytes s13.mem _ tmp2Addr.toNat hsame,
      u64At_memWrite64 fc1Cpu.mem tmp2Addr 1#64 (hStkWin 32 (by omega) (by omega)).noWrap]; rfl
  have hfc2_res : HoldsU64 fc2Cpu.mem a.out (ref a.preset m a.state) := by
    have hres := hGC2.result.2
    change u64At fc2Cpu.mem a.out =
      (SaturatingSub.saturatingSub (UInt64.ofNat (u64At s13.mem tmp1Addr.toNat))
        (UInt64.ofNat (u64At s13.mem tmp2Addr.toNat))).toNat at hres
    rw [hfc2_tmp1, hfc2_tmp2] at hres
    refine ⟨UInt64.toNat_lt _, ?_⟩
    rw [ref_eq_saturatingSub]; exact hres
  have hfc2_sp : fc2Cpu.reg 2#5 = e.cpu.reg 2#5 - 48#64 := by rw [hSp_fc2, hs13_sp]
  have hfc2_a0 : (fc2Cpu.reg 10#5).toNat = Status.OK := by simpa [project] using hGC2.result.1
  have hfc2_out : ∀ q, ¬Within a.out 8 q → fc2Cpu.mem q = s13.mem q := fun q hnw =>
    hGC2.unchanged q hnw (fun h => h) (fun hst => by change stack eC2 q at hst; unfold stack at hst; dsimp only [eC2] at hst; omega)
  have hfc2_main : ∀ i < 40, fc2Cpu.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i := fun i hi => by
    have himg : image e (e.base + BitVec.ofNat 64 i) := by
      unfold image Within; rw [hText, hBytesSz]; have := hWinMain.noWrap
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [hfc2_out _ (fun hw => hadm.dataApart _ hw himg), hs13_mem]
    exact hs8_main i hi
  -- Tail: p13 (+0x22 c.ldsp ra, 32(sp)), p14 (+0x24 c.addi16sp sp, 48), p15 (+0x26 c.jr ra)
  obtain ⟨s14, hs14_val⟩ : ∃ s14, s14 = cpuStep fc2Cpu pInst13 := ⟨_, rfl⟩
  have hWinL_p13 : RAMWindow (fc2Cpu.reg 2#5 + (32#12 : BitVec 12).signExtend 64) 8 := by
    rw [hfc2_sp, show (32#12 : BitVec 12).signExtend 64 = 32#64 from rfl, h48_add32]; exact hStkWin 16 (by omega) (by omega)
  have hAlignL_p13 : (fc2Cpu.reg 2#5 + (32#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [hfc2_sp, show (32#12 : BitVec 12).signExtend 64 = 32#64 from rfl, h48_add32]; exact hStkAlign 16 (by omega) (by omega) (by decide)
  have hCanL_p13 : canReadSpan e.canRead (fc2Cpu.reg 2#5 + (32#12 : BitVec 12).signExtend 64) 8 = true := by
    rw [hfc2_sp, show (32#12 : BitVec 12).signExtend 64 = 32#64 from rfl, h48_add32]; exact hStkCR 16 (by omega) (by omega)
  obtain ⟨m14, hm14, hb14, ha14⟩ := step_rvc_load8 fc2Sail fc2Cpu hb_fc2 ha_fc2 e.base 40 (linkedByte hi1 lo1 hi2 lo2)
    34 (by omega) hWinMain hAlignMain (by decide)
    (by rw [hPc_fc2]; exact hMainSpan 34 2 (by decide))
    (fun h => by
      rw [hPc_fc2] at h
      have hf := is_aligned4_false_of_mod4_eq2
        (mod4_eq2_of_base hAlignMain (off := 34) (by have := hWinMain.noWrap; unfold Fits at this; omega) (by decide))
      rw [h] at hf; cases hf)
    hfc2_main hPc_fc2 0x7082#16 (by simp [linkedByte]; decide) (by decide)
    pInst13 2#5 1#5 32#12 (dec_p13 fc2Sail hb_fc2) (by dsimp only [executeSupported, executeScalar, pInst13]; rfl)
    hWinL_p13 hAlignL_p13 hCanL_p13
  have hs14_def : s14 = cpuPut (cpuAdvance fc2Cpu 2) 1#5 (read64Mem fc2Cpu.mem (fc2Cpu.reg 2#5 + 32#64)) := by
    rw [hs14_val]; exact cpuStep_p13 fc2Cpu
  have ha14' : StateAgrees e.canRead m14 s14 := by
    rw [hs14_def]; simpa only [show (32#12 : BitVec 12).signExtend 64 = 32#64 from rfl] using ha14
  have hs14_pc : s14.pc = e.base + BitVec.ofNat 64 36 := by
    rw [hs14_def]; dsimp only [cpuPut, writeRegCpu, cpuAdvance]; rw [hPc_fc2, BitVec.add_assoc]; rfl
  have hs14_sp : s14.reg 2#5 = e.cpu.reg 2#5 - 48#64 := by
    rw [hs14_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hfc2_sp]
  have hs14_a0 : (s14.reg 10#5).toNat = Status.OK := by
    rw [hs14_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg]; exact hfc2_a0
  have hs14_ra : s14.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs14_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide), hfc2_sp, h48_add32]
    have hsp16_eq : ∀ j < 8, fc2Cpu.mem (e.cpu.reg 2#5 - 16#64 + BitVec.ofNat 64 j) =
        s2.mem (e.cpu.reg 2#5 - 16#64 + BitVec.ofNat 64 j) := fun j hj => by
      have hw : Within (e.cpu.reg 2#5 - 16#64).toNat 8 (e.cpu.reg 2#5 - 16#64 + BitVec.ofNat 64 j) := by
        unfold Within; rw [addr_add_toNat_8 (hStkWin 16 (by omega) (by omega)).noWrap j hj]; omega
      have hst : stack e (e.cpu.reg 2#5 - 16#64 + BitVec.ofNat 64 j) := hStkIn 16 (by omega) (by omega) j hj
      have hnw_out : ¬Within a.out 8 (e.cpu.reg 2#5 - 16#64 + BitVec.ofNat 64 j) := fun h =>
        (hadm.stackApart _ hst).2.2 h
      have hdisj : ¬Within tmp2Addr.toNat 8 (e.cpu.reg 2#5 - 16#64 + BitVec.ofNat 64 j) ∧
          ¬Within tmp1Addr.toNat 8 (e.cpu.reg 2#5 - 16#64 + BitVec.ofNat 64 j) ∧
          ¬stack eC1 (e.cpu.reg 2#5 - 16#64 + BitVec.ofNat 64 j) ∧
          ¬Within (e.cpu.reg 2#5 - 48#64).toNat 8 (e.cpu.reg 2#5 - 16#64 + BitVec.ofNat 64 j) := by
        unfold Within at hw ⊢; unfold stack; dsimp only [eC1]
        rw [hSpSubNat 16 (by omega)] at hw
        have : tmp2Addr.toNat = (e.cpu.reg 2#5).toNat - 32 := hSpSubNat 32 (by omega)
        have : tmp1Addr.toNat = (e.cpu.reg 2#5).toNat - 40 := hSpSubNat 40 (by omega)
        have : (e.cpu.reg 2#5 - 48#64).toNat = (e.cpu.reg 2#5).toNat - 48 := hSpSubNat 48 (by omega)
        have : (s6.reg 2).toNat = (e.cpu.reg 2#5).toNat - 48 := by
          rw [show (2 : Reg) = 2#5 from rfl, hs6_sp, hSpSubNat 48 (by omega)]
        omega
      rw [hfc2_out _ hnw_out, hs13_mem, hs8_mem_eq,
        memWrite64_outside _ _ _ (hStkWin 32 (by omega) (by omega)).noWrap _ hdisj.1,
        hfc1_out _ hdisj.2.1 hdisj.2.2.1, hs6_mem, hs3_mem_eq,
        memWrite64_outside _ _ _ (hStkWin 48 (by omega) (by omega)).noWrap _ hdisj.2.2.2]
    have h0 := hsp16_eq 0 (by omega); simp only [BitVec.add_zero] at h0
    simp only [read64Mem, h0, hsp16_eq 1 (by omega), hsp16_eq 2 (by omega), hsp16_eq 3 (by omega),
      hsp16_eq 4 (by omega), hsp16_eq 5 (by omega), hsp16_eq 6 (by omega), hsp16_eq 7 (by omega)]
    rw [hs2_mem_eq]
    exact read64Mem_memWrite64_self e.cpu.mem (e.cpu.reg 2#5 - 16#64) (e.cpu.reg 1#5) (hStkWin 16 (by omega) (by omega)).noWrap
  have hs14_mem : s14.mem = fc2Cpu.mem := by rw [hs14_def]; rfl
  -- Step p14: +0x24 c.addi16sp sp, 48
  obtain ⟨s15, hs15_val⟩ : ∃ s15, s15 = cpuStep s14 pInst14 := ⟨_, rfl⟩
  obtain ⟨m15, hm15, hb15, ha15⟩ := step_rvc_gpr m14 s14 hb14 ha14' e.base 40 (linkedByte hi1 lo1 hi2 lo2)
    36 (by omega) hWinMain hAlignMain (by decide)
    (by rw [hs14_pc]; exact hMainSpan 36 2 (by decide))
    (fun _ => by rw [hs14_pc]; exact hMainSpan 36 4 (by decide))
    (fun i hi => hs14_mem ▸ hfc2_main i hi) hs14_pc 0x6145#16 (by simp [linkedByte]; decide) (by decide)
    pInst14 (.Make_instruction_I (.ITYPE (0x030#12, .Regidx 2#5, .Regidx 2#5, .ADDI)))
    2#5 (s14.reg 2#5 + (0x030#12 : BitVec 12).signExtend 64)
    (dec_p14 m14 hb14) (by dsimp only [executeSupported, executeScalar, pInst14]; rfl)
    (exec_ITYPE (setNextPC m14 (cpuAdvance s14 2).pc) s14 (ha14'.regs.next _) 0x030#12 2#5 2#5 .ADDI)
  have hs15_def : s15 = cpuPut (cpuAdvance s14 2) 2#5 (s14.reg 2#5 + (0x030#12 : BitVec 12).signExtend 64) := by
    rw [hs15_val]; exact cpuStep_p14 s14
  have hs15_pc : s15.pc = e.base + BitVec.ofNat 64 38 := by
    rw [hs15_def]; dsimp only [cpuPut, writeRegCpu, cpuAdvance]; rw [hs14_pc, BitVec.add_assoc]; rfl
  have hs15_sp : s15.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs15_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide), hs14_sp, h48_add48]
  have hs15_ra : s15.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs15_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs14_ra]
  have hs15_a0 : (s15.reg 10#5).toNat = Status.OK := by
    rw [hs15_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg]; exact hs14_a0
  have hs15_mem : s15.mem = fc2Cpu.mem := by rw [hs15_def]; exact hs14_mem
  have ha15' : StateAgrees e.canRead m15 s15 := hs15_def.symm ▸ ha15
  -- Step p15: +0x26 c.jr ra (done!)
  obtain ⟨s16, hs16_val⟩ : ∃ s16, s16 = cpuStep s15 pInst15 := ⟨_, rfl⟩
  obtain ⟨m16, hm16, hb16, ha16⟩ := step_rvc_jr m15 s15 hb15 ha15' e.base 40 (linkedByte hi1 lo1 hi2 lo2)
    38 (by omega) hWinMain hAlignMain (by decide)
    (by rw [hs15_pc]; exact hMainSpan 38 2 (by decide))
    (fun h => by
      rw [hs15_pc] at h
      have hf := is_aligned4_false_of_mod4_eq2
        (mod4_eq2_of_base hAlignMain (off := 38) (by have := hWinMain.noWrap; unfold Fits at this; omega) (by decide))
      rw [h] at hf; cases hf)
    (fun i hi => hs15_mem ▸ hfc2_main i hi) hs15_pc (by simp [linkedByte]; decide) (hs15_ra ▸ hRa2)
  have hs16_def : s16 = { s15 with pc := s15.reg 1#5 } := by rw [hs16_val]; exact cpuStep_p15 s15
  have hs16_pc : s16.pc = e.cpu.reg 1 := by
    rw [hs16_def, show (1 : Reg) = 1#5 from rfl]; exact hs15_ra
  have hs16_sp : s16.reg 2#5 = e.cpu.reg 2#5 := by
    change s16.regs 2#5 = e.cpu.reg 2#5; rw [hs16_def]; exact hs15_sp
  have hs16_a0 : (s16.reg 10#5).toNat = Status.OK := by
    change (s16.regs 10#5).toNat = Status.OK; rw [hs16_def]; exact hs15_a0
  have hs16_mem : s16.mem = fc2Cpu.mem := by rw [hs16_def]; exact hs15_mem
  have hs16_pres : ∀ (r' : Reg), r' ≠ 1#5 → r' ≠ 2#5 → r' ≠ 5#5 → r' ≠ 10#5 → r' ≠ 11#5 → r' ≠ 12#5 →
      fc1Cpu.reg r' = s6.reg r' → fc2Cpu.reg r' = s13.reg r' → s16.reg r' = e.cpu.reg r' :=
    fun r' hr1 hr2 hr5 hr10 hr11 hr12 hc1 hc2 => by
      have hs16_eq : s16.reg r' = s15.reg r' := by
        rw [hs16_def]; rfl
      have hs15_eq : s15.reg r' = fc2Cpu.reg r' := by
        rw [hs15_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ hr2, cpuAdvance_reg,
          hs14_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ hr1, cpuAdvance_reg]
      have hs13_eq : s13.reg r' = fc1Cpu.reg r' := by
        rw [hs13_def, cpu_with_pc_reg, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ hr1,
          hs12_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ hr1, cpuAdvance_reg,
          hs11_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ hr12, cpuAdvance_reg,
          hs10_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ hr11, cpuAdvance_reg,
          hs9_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ hr10, cpuAdvance_reg]
        have hs8_eq : s8.reg r' = s7.reg r' := by
          rw [hs8_def]; rfl
        rw [hs8_eq, hs7_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ hr5, cpuAdvance_reg]
      have hs6_eq : s6.reg r' = e.cpu.reg r' := by
        rw [hs6_def, cpu_with_pc_reg, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ hr1,
          hs5_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ hr1, cpuAdvance_reg,
          hs4_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ hr11, cpuAdvance_reg]
        have hs3_eq : s3.reg r' = s2.reg r' := by
          rw [hs3_def]; rfl
        have hs2_eq : s2.reg r' = s1.reg r' := by
          rw [hs2_def]; rfl
        rw [hs3_eq, hs2_eq, hs1_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ hr2, cpuAdvance_reg]
      rw [hs16_eq, hs15_eq, hc2, hs13_eq, hc1, hs6_eq]
  have hs16_cs : ∀ r ∈ lp64dPreservedRegs, s16.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr
    rcases (by simpa [lp64dPreservedRegs] using hr :
      r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 8 ∨ r = 9 ∨ r = 18 ∨ r = 19 ∨ r = 20 ∨
      r = 21 ∨ r = 22 ∨ r = 23 ∨ r = 24 ∨ r = 25 ∨ r = 26 ∨ r = 27) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs16_sp
    all_goals
      exact hs16_pres _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (hRetC1.2 _ hr) (hRetC2.2 _ hr)
  have hs16_ret : Returned e ⟨m16, s16⟩ := ⟨hs16_pc, hs16_cs⟩
  -- Assemble full SailDWalk
  let evsPost := [mkEvent fc2Cpu pInst13, mkEvent s14 pInst14, mkEvent s15 pInst15]
  have ha16' : StateAgrees e.canRead m16 s16 := hs16_def.symm ▸ ha16
  have hwPost : SailDWalk e.canRead 0 fc2Sail fc2Cpu m16 s16 evsPost :=
    SailDWalk.step (by rfl) (by rfl) hm14 hs14_val ha14' (
      SailDWalk.step (by rfl) (by rfl) hm15 hs15_val ha15' (
      SailDWalk.done (by rfl) hm16 hs16_val ha16'))
  have hwAfterC1 : SailDWalk e.canRead 0 fc1Sail fc1Cpu m16 s16
      ([mkEvent fc1Cpu pInst6, mkEvent s7 pInst7, mkEvent s8 pInst8, mkEvent s9 pInst9,
        mkEvent s10 pInst10, mkEvent s11 (pInst11 hi2), mkEvent s12 (pInst12 lo2)] ++
        (evsC2 ++ evsPost)) :=
    SailDWalk.step (by rfl) (by rfl) hm7 hs7_val ha7' (
      SailDWalk.step (by rfl) (by rfl) hm8 hs8_val ha8' (
      SailDWalk.step (by rfl) (by rfl) hm9 hs9_val ha9' (
      SailDWalk.step (by rfl) (by rfl) hm10 hs10_val ha10' (
      SailDWalk.step (by rfl) (by rfl) hm11 hs11_val ha11' (
      SailDWalk.step (by rfl) (by rfl) hm12 hs12_val ha12' (
      SailDWalk.call (by rfl) hm13 hs13_val ha13' (hLift2 m16 s16 evsPost hwPost)))))))
  let evs :=
    [mkEvent e.cpu pInst0, mkEvent s1 pInst1, mkEvent s2 pInst2, mkEvent s3 pInst3,
     mkEvent s4 (pInst4 hi1), mkEvent s5 (pInst5 lo1)] ++
    (evsC1 ++
      ([mkEvent fc1Cpu pInst6, mkEvent s7 pInst7, mkEvent s8 pInst8, mkEvent s9 pInst9,
        mkEvent s10 pInst10, mkEvent s11 (pInst11 hi2), mkEvent s12 (pInst12 lo2)] ++
        (evsC2 ++ evsPost)))
  have hwAll : SailDWalk e.canRead 0 e.sail e.cpu m16 s16 evs :=
    SailDWalk.step (by rfl) (by rfl) hm1 hs1_val ha1' (
      SailDWalk.step (by rfl) (by rfl) hm2 hs2_val ha2' (
      SailDWalk.step (by rfl) (by rfl) hm3 hs3_val ha3' (
      SailDWalk.step (by rfl) (by rfl) hm4 hs4_val ha4' (
      SailDWalk.step (by rfl) (by rfl) hm5 hs5_val ha5' (
      SailDWalk.call (by rfl) hm6 hs6_val ha6' (hLift1 _ _ _ hwAfterC1))))))
  -- Trace summaries: length, calls, stack, reads, writes
  have hLenEvs : evs.length = (if 1 < GetCurrentEpoch.ref a.preset m a.state then 37 else 36) := by
    dsimp only [evs, evsPost]
    simp only [List.length_append, List.length_cons, List.length_nil]
    rw [hLenC1, hLenC2, hs13_a0, hs13_a1, hfc2_tmp1, hfc2_tmp2]
    by_cases hgt : 1 < GetCurrentEpoch.ref a.preset m a.state <;> simp [hgt] <;> omega
  have hCalls : calls e evs = ["lantern_get_current_epoch", "lantern_compute_epoch_at_slot", "lantern_saturating_sub"] := by
    have hmap : ∀ (xs : List Event), calls e xs = (xs.filterMap Event.target).map e.calleeName := fun xs => by
      induction xs with
      | nil => rfl
      | cons x xs ih =>
        unfold calls at ih ⊢
        cases ht : x.target <;> simp [ht, ih]
    rw [hmap]
    dsimp only [evs, evsPost]
    simp only [List.filterMap_append, hTgtC1, hTgtC2]
    dsimp only [mkEvent, targetAt, _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.targetAt, pInst0, pInst1, pInst2, pInst3, pInst4, pInst5,
      pInst6, pInst7, pInst8, pInst9, pInst10, pInst11, pInst12, pInst13, pInst14, pInst15]
    simp only [List.filterMap_cons, List.filterMap_nil, List.append_nil,
      List.cons_append, List.nil_append, List.map_cons, List.map_nil]
    rw [sail_update_even _ hTgt1_2, hTgt1, sail_update_even _ hTgt2_2, hTgt2, hName1, hName3, hName2]
  have hStkAddr_in : ∀ (off : Nat) (hge : 8 ≤ off) (hle : off ≤ 64) (j : Nat) (hj : j < 8),
      stack e (e.cpu.reg 2#5 - BitVec.ofNat 64 off + BitVec.ofNat 64 j) := hStkIn
  have hFilter_stk : ∀ (off : Nat) (hge : 8 ≤ off) (hle : off ≤ 64) (w : Bool),
      ((DataAccess.addresses ⟨w, e.cpu.reg 2#5 - BitVec.ofNat 64 off, 8⟩).filter
        fun p => !decide (stack e p) && !decide (image e p)) = [] := fun off hge hle w => by
    rw [List.filter_eq_nil_iff]
    intro p hp
    simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
    obtain ⟨j, hj, rfl⟩ := hp
    have hst : stack e (e.cpu.reg 2#5 - BitVec.ofNat 64 off + BitVec.ofNat 64 j) := hStkAddr_in off hge hle j hj
    simp [hst]
  have hReads : dataBytes e false evs =
      (DataAccess.addresses ⟨false, BitVec.ofNat 64 a.state + 48#64, 8⟩).filter
        (fun p => !decide (stack e p) && !decide (image e p)) := by
    have hdb : ∀ (xs : List Event), dataBytes e false xs =
        (((xs.flatMap Event.accesses).filter fun da => da.write == false).flatMap
          DataAccess.addresses).filter fun p => !decide (stack e p) && !decide (image e p) := fun _ => rfl
    rw [hdb]
    dsimp only [evs, evsPost]
    simp only [List.flatMap_append, List.filter_append, hRdC1, hRdC2]
    dsimp only [mkEvent, dataAccessesAt, _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.dataAccessesAt,
      _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.dataAccesses,
      pInst0, pInst1, pInst2, pInst3, pInst4, pInst5,
      pInst6, pInst7, pInst8, pInst9, pInst10, pInst11, pInst12, pInst13, pInst14, pInst15]
    simp
    rw [hs6_a0, hs6_sp, hs10_sp, hs13_a0, hs13_a1, hfc2_sp,
      show e.cpu.reg 2#5 - 48#64 - 16#64 = e.cpu.reg 2#5 - 64#64 from by rw [BitVec.sub_sub]; rfl,
      show e.cpu.reg 2#5 - 48#64 + 32#64 = e.cpu.reg 2#5 - 16#64 from h48_add32,
      show tmp1Addr = e.cpu.reg 2#5 - 40#64 from rfl,
      show tmp2Addr = e.cpu.reg 2#5 - 32#64 from rfl]
    rw [hFilter_stk 64 (by omega) (by omega) false,
        hFilter_stk 48 (by omega) (by omega) false,
        hFilter_stk 40 (by omega) (by omega) false,
        hFilter_stk 32 (by omega) (by omega) false,
        hFilter_stk 16 (by omega) (by omega) false]
    simp only [List.append_nil]
  have hWrites : dataBytes e true evs = DataAccess.addresses ⟨true, BitVec.ofNat 64 a.out, 8⟩ := by
    have hdb : ∀ (xs : List Event), dataBytes e true xs =
        (((xs.flatMap Event.accesses).filter fun da => da.write == true).flatMap
          DataAccess.addresses).filter fun p => !decide (stack e p) && !decide (image e p) := fun _ => rfl
    rw [hdb]
    dsimp only [evs, evsPost]
    simp only [List.flatMap_append, List.filter_append, hWrC1, hWrC2]
    dsimp only [mkEvent, dataAccessesAt, _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.dataAccessesAt,
      _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.dataAccesses,
      pInst0, pInst1, pInst2, pInst3, pInst4, pInst5,
      pInst6, pInst7, pInst8, pInst9, pInst10, pInst11, pInst12, pInst13, pInst14, pInst15]
    simp
    rw [hs1_sp, hs2_sp, hs6_sp, hs6_a1, hs7_sp, hs13_a2, h48_add32, h48_add16,
      show e.cpu.reg 2#5 - 48#64 - 16#64 = e.cpu.reg 2#5 - 64#64 from by rw [BitVec.sub_sub]; rfl,
      show tmp1Addr = e.cpu.reg 2#5 - 40#64 from rfl,
      show tmp2Addr = e.cpu.reg 2#5 - 32#64 from rfl]
    rw [hFilter_stk 16 (by omega) (by omega) true,
        hFilter_stk 48 (by omega) (by omega) true,
        hFilter_stk 64 (by omega) (by omega) true,
        hFilter_stk 40 (by omega) (by omega) true,
        hFilter_stk 32 (by omega) (by omega) true]
    simp only [List.nil_append]
    rw [List.filter_eq_self]
    intro p hp
    simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
    obtain ⟨j, hj, rfl⟩ := hp
    have hw : spec.writable m a (BitVec.ofNat 64 a.out + BitVec.ofNat 64 j) := by
      have ho_bv : (BitVec.ofNat 64 a.out).toNat = a.out := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ho_lt]
      change Within a.out 8 (BitVec.ofNat 64 a.out + BitVec.ofNat 64 j)
      unfold Within; rw [addr_add_toNat_8 (by rw [ho_bv]; exact ho_fit) j hj, ho_bv]; omega
    have hns : ¬stack e (BitVec.ofNat 64 a.out + BitVec.ofNat 64 j) := fun hst => (hadm.stackApart _ hst).2.2 hw
    have hni : ¬image e (BitVec.ofNat 64 a.out + BitVec.ofNat 64 j) := hadm.dataApart _ hw
    simp [hns, hni]
  have hStackUse : stackUse e evs ≤ 64 := by
    unfold stackUse
    apply foldl_max_le _ 0 64 (Nat.zero_le 64)
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨ev, hev, rfl⟩ := hx
    have hsp_cases : ev.sp = e.cpu.reg 2#5 ∨ ev.sp = e.cpu.reg 2#5 - 48#64 ∨ ev.sp = e.cpu.reg 2#5 - 64#64 := by
      simp only [evs, evsPost, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with (rfl | rfl | rfl | rfl | rfl | rfl) | hevC1 | (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | hevC2 | (rfl | rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hs1_sp)
      · exact Or.inr (Or.inl hs2_sp)
      · exact Or.inr (Or.inl hs3_sp)
      · exact Or.inr (Or.inl hs4_sp)
      · exact Or.inr (Or.inl hs5_sp)
      · rcases hSpC1 ev hevC1 with h | h
        · exact Or.inr (Or.inl (h.trans hs6_sp))
        · exact Or.inr (Or.inr (by rw [h, hs6_sp, BitVec.sub_sub]; rfl))
      · exact Or.inr (Or.inl hfc1_sp)
      · exact Or.inr (Or.inl hs7_sp)
      · exact Or.inr (Or.inl hs8_sp)
      · exact Or.inr (Or.inl hs9_sp)
      · exact Or.inr (Or.inl hs10_sp)
      · exact Or.inr (Or.inl hs11_sp)
      · exact Or.inr (Or.inl hs12_sp)
      · exact Or.inr (Or.inl ((hSpC2 ev hevC2).trans hs13_sp))
      · exact Or.inr (Or.inl hfc2_sp)
      · exact Or.inr (Or.inl hs14_sp)
      · exact Or.inl hs15_sp
    rw [show (2 : Reg) = 2#5 from rfl]
    rcases hsp_cases with h | h | h
    · rw [h, BitVec.sub_self]; exact Nat.zero_le 64
    · rw [h, show e.cpu.reg 2#5 - (e.cpu.reg 2#5 - 48#64) = 48#64 from by
        rw [BitVec.sub_eq_add_neg, BitVec.neg_sub, ← BitVec.add_assoc, ← BitVec.sub_eq_add_neg, BitVec.sub_self, BitVec.zero_add]]; decide
    · rw [h, show e.cpu.reg 2#5 - (e.cpu.reg 2#5 - 64#64) = 64#64 from by
        rw [BitVec.sub_eq_add_neg, BitVec.neg_sub, ← BitVec.add_assoc, ← BitVec.sub_eq_add_neg, BitVec.sub_self, BitVec.zero_add]]; decide
  have hGuar : spec.Guarantees .riscv64 stepBound (stack e) m a (project e s16 evs) :=
    { result := ⟨hs16_a0, by change HoldsU64 s16.mem a.out (ref a.preset m a.state); rw [hs16_mem]; exact hfc2_res⟩
      writes := fun p hp => by
        change p ∈ dataBytes e true evs at hp
        rw [hWrites] at hp
        simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
        obtain ⟨j, hj, rfl⟩ := hp
        have ho_bv : (BitVec.ofNat 64 a.out).toNat = a.out := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ho_lt]
        exact Or.inl (by
          change Within a.out 8 _
          unfold Within
          rw [addr_add_toNat_8 (by rw [ho_bv]; exact ho_fit) j hj, ho_bv]; omega)
      reads := fun p hp => by
        change p ∈ dataBytes e false evs at hp
        rw [hReads] at hp
        rw [List.mem_filter] at hp
        simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
        obtain ⟨⟨j, hj, rfl⟩, _⟩ := hp
        have hmin : 56 ≤ GetCurrentEpoch.beaconStateMinBytes a.preset := by cases a.preset <;> decide
        exact Or.inl (by
          change Within a.state (GetCurrentEpoch.beaconStateMinBytes a.preset) _
          unfold Within
          have hadd : (BitVec.ofNat 64 a.state + 48#64 + BitVec.ofNat 64 j).toNat = a.state + 48 + j := by
            rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
            have h1 : a.state < 2 ^ 64 := by unfold Fits at hs_fit; omega
            have h2 : a.state + 48 < 2 ^ 64 := by unfold Fits at hs_fit; omega
            rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt (by decide : 48 < 2 ^ 64),
                Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by unfold Fits at hs_fit; omega)]
          rw [hadd]; omega)
      unchanged := fun q hnw _ hns => by
        change s16.mem q = m q
        have hnw_tmp2 : ¬Within tmp2Addr.toNat 8 q := fun hw =>
          hns (hStkWithin 32 (by omega) (by omega) q hw)
        have hnw_tmp1 : ¬Within tmp1Addr.toNat 8 q := fun hw =>
          hns (hStkWithin 40 (by omega) (by omega) q hw)
        have hns_c1 : ¬stack eC1 q := fun hst => by
          apply hns; unfold stack at hst ⊢; dsimp only [eC1] at hst
          rw [show (2 : Reg) = 2#5 from rfl] at hst ⊢
          rw [hs6_sp, hSpSubNat 48 (by omega)] at hst; rw [hSb]; omega
        rw [hs16_mem, hfc2_out q hnw, hs13_mem, hs8_mem_eq,
          memWrite64_outside _ _ _ (hStkWin 32 (by omega) (by omega)).noWrap q hnw_tmp2,
          hfc1_out q hnw_tmp1 hns_c1, hs6_out q hns]
      rollback := fun hne => absurd hs16_a0 hne
      noFailedEffects := fun _ => rfl
      calls := fun c hc => by
        change c ∈ calls e evs at hc
        rw [hCalls] at hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl <;> simp [spec, GetPreviousEpoch.spec]
      stack := hStackUse
      steps := by
        change evs.length ≤ stepBound m a
        rw [hLenEvs]; dsimp only [stepBound]; split <;> omega
      effects := rfl }
  exact ⟨m16, s16, evs, hwAll, hGuar, hs16_ret, hReads, hWrites, hCalls, hLenEvs⟩

theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a hent ⟨⟨_, hadm⟩, hpreset⟩
  have hfix : fixEnv e := ⟨a.preset, hpreset⟩
  obtain ⟨fSail, fCpu, evs, hwalk, hguar, hret, _, _, _, _⟩ := eval_fn e m a hent hfix hadm hpreset
  refine ⟨⟨⟨fSail, fCpu⟩, project e fCpu evs, evs, ?_, rfl⟩, ?_⟩
  · rw [hpreset.2.2.2.2.2.2.1]; exact hwalk
  · intro f' run' ⟨evs', hw', hproj⟩
    rw [hpreset.2.2.2.2.2.2.1] at hw'
    obtain ⟨rfl, rfl, rfl⟩ := SailDWalk.unique hw' hwalk
    rw [hproj]
    exact ⟨hguar, hret⟩

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent₁ hent₂ ⟨⟨_, hadm₁⟩, hpr₁⟩ ⟨⟨_, hadm₂⟩, hpr₂⟩
    hsame hpubBytes hex₁ hex₂
  obtain ⟨fS₁, fC₁, evs₁, hwalk₁, _, _, hRd₁, hWr₁, hCal₁, hLen₁⟩ :=
    eval_fn e₁ m₁ a hent₁ ⟨a.preset, hpr₁⟩ hadm₁ hpr₁
  obtain ⟨fS₂, fC₂, evs₂, hwalk₂, _, _, hRd₂, hWr₂, hCal₂, hLen₂⟩ :=
    eval_fn e₂ m₂ a hent₂ ⟨a.preset, hpr₂⟩ hadm₂ hpr₂
  obtain ⟨evs₁', hw₁', hproj₁⟩ := hex₁
  rw [hpr₁.2.2.2.2.2.2.1] at hw₁'
  obtain ⟨rfl, rfl, rfl⟩ := SailDWalk.unique hw₁' hwalk₁
  obtain ⟨evs₂', hw₂', hproj₂⟩ := hex₂
  rw [hpr₂.2.2.2.2.2.2.1] at hw₂'
  obtain ⟨rfl, rfl, rfl⟩ := SailDWalk.unique hw₂' hwalk₂
  rcases hsame with ⟨hbase, htext, _, hbound, _, _, hsp, _⟩
  have hStkEq : ∀ p, stack e₁ p ↔ stack e₂ p := fun p => by
    unfold stack; rw [hsp, hbound]
  have hImgEq : ∀ p, image e₁ p ↔ image e₂ p := fun p => by
    unfold image; rw [hbase, htext]
  rw [hproj₁, hproj₂]
  have hRdEq : (project e₁ f₁.cpu evs₁').reads = (project e₂ f₂.cpu evs₂').reads := by
    change dataBytes e₁ false evs₁' = dataBytes e₂ false evs₂'
    rw [hRd₁, hRd₂]
    apply congrArg (fun f => List.filter f (DataAccess.addresses ⟨false, BitVec.ofNat 64 a.state + 48#64, 8⟩))
    funext p
    by_cases hs1 : stack e₁ p <;> by_cases hi1 : image e₁ p
    · simp [hs1, hi1, (hStkEq p).mp hs1, (hImgEq p).mp hi1]
    · simp [hs1, hi1, (hStkEq p).mp hs1, mt (hImgEq p).mpr hi1]
    · simp [hs1, hi1, mt (hStkEq p).mpr hs1, (hImgEq p).mp hi1]
    · simp [hs1, hi1, mt (hStkEq p).mpr hs1, mt (hImgEq p).mpr hi1]
  have hWrEq : (project e₁ f₁.cpu evs₁').writes = (project e₂ f₂.cpu evs₂').writes := by
    change dataBytes e₁ true evs₁' = dataBytes e₂ true evs₂'
    rw [hWr₁, hWr₂]
  have hCalEq : (project e₁ f₁.cpu evs₁').calls = (project e₂ f₂.cpu evs₂').calls := by
    change calls e₁ evs₁' = calls e₂ evs₂'
    rw [hCal₁, hCal₂]
  have hRefEq : GetCurrentEpoch.ref a.preset m₁ a.state = GetCurrentEpoch.ref a.preset m₂ a.state := by
    have hmin : 56 ≤ GetCurrentEpoch.beaconStateMinBytes a.preset := by cases a.preset <;> decide
    have hsame8 : ∀ k < 8, m₁ (BitVec.ofNat 64 (a.state + 48 + k)) = m₂ (BitVec.ofNat 64 (a.state + 48 + k)) := fun k hk => by
      apply hpubBytes
      · change Within a.state (GetCurrentEpoch.beaconStateMinBytes a.preset) _
        unfold Within
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hent₁.2.1; unfold Fits at this; omega)]
        omega
      · exact not_false
    have hu := u64At_of_sameBytes m₁ m₂ (a.state + 48) hsame8
    simp only [GetCurrentEpoch.ref, GetCurrentEpoch.stateAt, GetCurrentEpoch.beaconStateSlotOffset, hu]
  have hStepEq : (project e₁ f₁.cpu evs₁').steps = (project e₂ f₂.cpu evs₂').steps := by
    change evs₁'.length = evs₂'.length
    rw [hLen₁, hLen₂, hRefEq]
  exact ⟨hRdEq, hWrEq, hCalEq, rfl, hStepEq⟩

section Witness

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

private def nvHi1 : BitVec 20 := 0#20
private def nvLo1 : BitVec 12 := 0xf8#12
private def nvHi2 : BitVec 20 := 0#20
private def nvLo2 : BitVec 12 := 0x1e6#12
private def nvHi3 : BitVec 20 := 0#20
private def nvLo3 : BitVec 12 := 0x1f8#12

private def nvBase : Addr := 0x80000000#64
private def nvC1Base : Addr := 0x80000100#64
private def nvC2Base : Addr := 0x80000200#64
private def nvC3Base : Addr := 0x80000300#64
private def nvSp : Addr := 0x90000000#64
private def nvRa : Addr := 0x80001000#64
private def nvArgs : Args := ⟨.mainnet, 0x81000000, 0x82000000⟩

private def nvCallerBytes : List (BitVec 8) :=
  List.ofFn (fun i : Fin 40 => linkedByte nvHi1 nvLo1 nvHi2 nvLo2 i.1)
private def nvC1Bytes : List (BitVec 8) :=
  List.ofFn (fun i : Fin 22 => _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.linkedByte nvHi3 nvLo3 i.1)
private def nvC2Bytes : List (BitVec 8) :=
  List.ofFn (fun i : Fin 20 => _root_.Lantern.RISCV64.lantern_saturating_sub.linkedByte i.1)
private def nvC3Bytes : List (BitVec 8) :=
  List.ofFn (fun i : Fin 10 => (_root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.presetBytes .mainnet)[i.1]!.toBitVec)

private theorem nvCallerBytes_len : nvCallerBytes.length = 40 := List.length_ofFn
private theorem nvC1Bytes_len : nvC1Bytes.length = 22 := List.length_ofFn
private theorem nvC2Bytes_len : nvC2Bytes.length = 20 := List.length_ofFn
private theorem nvC3Bytes_len : nvC3Bytes.length = 10 := List.length_ofFn

private theorem list_getElem!_eq (l : List (BitVec 8)) (i : Nat) (hi : i < l.length) :
    l[i]! = l[i]'hi := by
  induction l generalizing i with
  | nil => simp at hi
  | cons _ tl ih =>
    cases i with
    | zero => rfl
    | succ j => simpa using ih j (Nat.lt_of_succ_lt_succ hi)

private theorem list_ofFn_get! {n : Nat} (f : Fin n → BitVec 8) (i : Nat) (hi : i < n) :
    (List.ofFn f)[i]! = f ⟨i, hi⟩ := by
  rw [list_getElem!_eq (List.ofFn f) i (by rw [List.length_ofFn]; exact hi), List.getElem_ofFn]

private def nvMem : Lantern.Reference.Memory := fun p =>
  if 0x80000000 ≤ p.toNat ∧ p.toNat < 0x80000000 + 40 then
    nvCallerBytes[p.toNat - 0x80000000]!
  else if 0x80000100 ≤ p.toNat ∧ p.toNat < 0x80000100 + 22 then
    nvC1Bytes[p.toNat - 0x80000100]!
  else if 0x80000200 ≤ p.toNat ∧ p.toNat < 0x80000200 + 20 then
    nvC2Bytes[p.toNat - 0x80000200]!
  else if 0x80000300 ≤ p.toNat ∧ p.toNat < 0x80000300 + 10 then
    nvC3Bytes[p.toNat - 0x80000300]!
  else
    0#8

private def nvSailMem : Std.ExtHashMap Nat (BitVec 8) :=
  fillBytes (fillBytes (fillBytes (fillBytes
    (fillZeros ∅ 0x80000000 0x80000000)
    0x80000000 nvCallerBytes)
    0x80000100 nvC1Bytes)
    0x80000200 nvC2Bytes)
    0x80000300 nvC3Bytes

private def nvCpu : CPU :=
  { pc := nvBase
    regs := fun r =>
      if r = 1#5 then nvRa
      else if r = 2#5 then nvSp
      else if r = 10#5 then addr nvArgs.state
      else if r = 11#5 then addr nvArgs.out
      else 0#64
    mem := nvMem }

private def nvSail : SailMachine :=
  scalarStateInit nvCpu.pc nvCpu.reg nvSailMem

private theorem nvSail_board : ScalarBoard nvSail :=
  scalarStateInit_board nvCpu.pc nvCpu.reg nvSailMem

private theorem nvSail_view : StateAgrees (fun a n => decide (RAMWindow a n)) nvSail nvCpu := by
  refine ⟨scalarStateInit_regsAgree nvCpu nvSailMem, ?_⟩
  intro p hp
  have hwin : RAMWindow p 1 := of_decide_eq_true hp
  change nvSailMem.get? p.toNat = some (nvMem p)
  dsimp only [nvSailMem]
  let m0 := fillZeros ∅ 0x80000000 0x80000000
  let m1 := fillBytes m0 0x80000000 nvCallerBytes
  let m2 := fillBytes m1 0x80000100 nvC1Bytes
  let m3 := fillBytes m2 0x80000200 nvC2Bytes
  by_cases hc3 : 0x80000300 ≤ p.toNat ∧ p.toNat < 0x80000300 + 10
  · have hlen : p.toNat - 0x80000300 < nvC3Bytes.length := by rw [nvC3Bytes_len]; omega
    have hhit := fillBytes_get?_hit m3 0x80000300 nvC3Bytes (p.toNat - 0x80000300) hlen
    rw [show 0x80000300 + (p.toNat - 0x80000300) = p.toNat by omega] at hhit
    rw [hhit]
    dsimp only [nvMem]
    have h0 : ¬(0x80000000 ≤ p.toNat ∧ p.toNat < 0x80000000 + 40) := by omega
    have h1 : ¬(0x80000100 ≤ p.toNat ∧ p.toNat < 0x80000100 + 22) := by omega
    have h2 : ¬(0x80000200 ≤ p.toNat ∧ p.toNat < 0x80000200 + 20) := by omega
    simp only [h0, h1, h2, hc3, and_self, ↓reduceIte]
    exact congrArg some (list_getElem!_eq nvC3Bytes (p.toNat - 0x80000300) hlen).symm
  · rw [fillBytes_get?_miss m3 0x80000300 nvC3Bytes p.toNat (by rw [nvC3Bytes_len]; omega)]
    by_cases hc2 : 0x80000200 ≤ p.toNat ∧ p.toNat < 0x80000200 + 20
    · have hlen : p.toNat - 0x80000200 < nvC2Bytes.length := by rw [nvC2Bytes_len]; omega
      have hhit := fillBytes_get?_hit m2 0x80000200 nvC2Bytes (p.toNat - 0x80000200) hlen
      rw [show 0x80000200 + (p.toNat - 0x80000200) = p.toNat by omega] at hhit
      rw [hhit]
      dsimp only [nvMem]
      have h0 : ¬(0x80000000 ≤ p.toNat ∧ p.toNat < 0x80000000 + 40) := by omega
      have h1 : ¬(0x80000100 ≤ p.toNat ∧ p.toNat < 0x80000100 + 22) := by omega
      simp only [h0, h1, hc2, and_self, ↓reduceIte]
      exact congrArg some (list_getElem!_eq nvC2Bytes (p.toNat - 0x80000200) hlen).symm
    · rw [fillBytes_get?_miss m2 0x80000200 nvC2Bytes p.toNat (by rw [nvC2Bytes_len]; omega)]
      by_cases hc1 : 0x80000100 ≤ p.toNat ∧ p.toNat < 0x80000100 + 22
      · have hlen : p.toNat - 0x80000100 < nvC1Bytes.length := by rw [nvC1Bytes_len]; omega
        have hhit := fillBytes_get?_hit m1 0x80000100 nvC1Bytes (p.toNat - 0x80000100) hlen
        rw [show 0x80000100 + (p.toNat - 0x80000100) = p.toNat by omega] at hhit
        rw [hhit]
        dsimp only [nvMem]
        have h0 : ¬(0x80000000 ≤ p.toNat ∧ p.toNat < 0x80000000 + 40) := by omega
        simp only [h0, hc1, and_self, ↓reduceIte]
        exact congrArg some (list_getElem!_eq nvC1Bytes (p.toNat - 0x80000100) hlen).symm
      · rw [fillBytes_get?_miss m1 0x80000100 nvC1Bytes p.toNat (by rw [nvC1Bytes_len]; omega)]
        by_cases hc0 : 0x80000000 ≤ p.toNat ∧ p.toNat < 0x80000000 + 40
        · have hlen : p.toNat - 0x80000000 < nvCallerBytes.length := by rw [nvCallerBytes_len]; omega
          have hhit := fillBytes_get?_hit m0 0x80000000 nvCallerBytes (p.toNat - 0x80000000) hlen
          rw [show 0x80000000 + (p.toNat - 0x80000000) = p.toNat by omega] at hhit
          rw [hhit]
          dsimp only [nvMem]
          simp only [hc0, and_self, ↓reduceIte]
          exact congrArg some (list_getElem!_eq nvCallerBytes (p.toNat - 0x80000000) hlen).symm
        · rw [fillBytes_get?_miss m0 0x80000000 nvCallerBytes p.toNat
              (by rw [nvCallerBytes_len]; have := hwin.1; right; omega),
            fillZeros_get? ∅ 0x80000000 0x80000000 p.toNat ⟨hwin.1, by have := hwin.2; omega⟩]
          simp [nvMem, hc0, hc1, hc2, hc3]

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  have hnvBase : nvBase.toNat = 0x80000000 := rfl
  have hnvC1Base : nvC1Base.toNat = 0x80000100 := rfl
  have hnvC2Base : nvC2Base.toNat = 0x80000200 := rfl
  have hnvC3Base : nvC3Base.toNat = 0x80000300 := rfl
  have hnvSp : nvSp.toNat = 0x90000000 := rfl
  have hnvRa : nvRa.toNat = 0x80001000 := rfl
  have hnvReg2 : nvCpu.reg 2 = nvSp := rfl
  have hnvState : (addr nvArgs.state).toNat = 0x81000000 := rfl
  have hnvOut : (addr nvArgs.out).toNat = 0x82000000 := rfl
  have hBytesLen : bytes0.size = 40 := rfl
  have hC1BytesLen : _root_.Lantern.Models.RISCV64.lantern_get_current_epoch.bytes0.size = 22 := rfl
  have hC3BytesLen : (_root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.presetBytes .mainnet).size = 10 := rfl
  let canWritePred : Addr → Nat → Bool := fun a n =>
    decide (RAMWindow a n ∧ ∀ k < n,
      ¬Within nvBase.toNat 40 (a + BitVec.ofNat 64 k) ∧
      ¬Within nvC1Base.toNat 24 (a + BitVec.ofNat 64 k) ∧
      ¬Within nvC2Base.toNat 20 (a + BitVec.ofNat 64 k) ∧
      ¬Within nvC3Base.toNat 10 (a + BitVec.ofNat 64 k))
  let e : Env :=
    { sail := nvSail
      cpu := nvCpu
      base := nvBase
      textBytes := bytes0.size
      entryOffset := 0
      bound := 64
      canRead := fun a n => decide (RAMWindow a n)
      canWrite := canWritePred
      calleeName := fun a =>
        if a = nvC1Base then "lantern_get_current_epoch"
        else if a = nvC2Base then "lantern_saturating_sub"
        else if a = nvC3Base then "lantern_compute_epoch_at_slot"
        else ""
      view := StateAgrees (fun a n => decide (RAMWindow a n)) nvSail nvCpu
      board := ScalarBoard nvSail
      imageRead := ∀ p, Within nvBase.toNat bytes0.size p → decide (RAMWindow p 1) = true
      placed := RAMWindow nvBase 40 ∧ nvBase.toNat % 4 = 0 ∧
        ∀ i < bytes0.size, nvCpu.mem (nvBase + BitVec.ofNat 64 i) = linkedByte nvHi1 nvLo1 nvHi2 nvLo2 i
      execRun := SailDWalk (fun a n => decide (RAMWindow a n)) 0 }
  have hPlaced : e.placed := ⟨by unfold RAMWindow; rw [hnvBase]; omega, by dsimp only [nvBase]; decide, fun i hi => by
    rw [hBytesLen] at hi
    dsimp only [nvCpu, nvMem]
    have hadd : (nvBase + BitVec.ofNat 64 i).toNat = 0x80000000 + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, hnvBase]
      simp [show (0x80000000 : Nat) + i < 2 ^ 64 by omega]
    have hc0 : 0x80000000 ≤ 0x80000000 + i ∧ 0x80000000 + i < 0x80000000 + 40 := by omega
    rw [hadd]; simp only [hc0, and_self, ↓reduceIte, Nat.add_sub_cancel_left]
    dsimp only [nvCallerBytes]; exact list_ofFn_get! _ i hi⟩
  have hpr : HasCalleePreset e .mainnet := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, fun _ h => of_decide_eq_true h, rfl,
      nvC1Base, nvC2Base, nvC3Base, nvHi1, nvHi2, nvHi3, nvLo1, nvLo2, nvLo3,
      rfl,
      by simp [e],
      by dsimp only [e, nvC1Base, nvC2Base]; decide,
      by dsimp only [e, nvC1Base, nvC2Base, nvC3Base]; decide,
      by decide, by decide, by decide, rfl,
      by unfold RAMWindow; rw [hnvC1Base]; omega, by decide,
      fun j hj => decide_eq_true (by
        unfold RAMWindow
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, hnvC1Base,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        omega),
      fun q hq => by
        unfold Within at hq; rw [hnvC1Base] at hq
        refine ⟨decide_eq_true (by unfold RAMWindow; omega), ?_, ?_, ?_⟩
        · simp only [e, stack, hnvReg2, hnvSp]; omega
        · simp only [e, image, Within, hnvBase, hBytesLen]; omega
        · simp only [e, canWritePred, decide_eq_true_eq]
          intro ⟨_, h⟩
          have h0 := (h 0 (by omega)).2.1
          simp only [BitVec.add_zero] at h0
          apply h0; unfold Within; rw [hnvC1Base]; omega,
      fun i hi => by
        rw [hC1BytesLen] at hi
        have hadd : (nvC1Base + BitVec.ofNat 64 i).toNat = 0x80000100 + i := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, hnvC1Base]
          simp [show (0x80000100 : Nat) + i < 2 ^ 64 by omega]
        have hc0 : ¬(0x80000000 ≤ 0x80000100 + i ∧ 0x80000100 + i < 0x80000000 + 40) := by omega
        have hc1 : 0x80000100 ≤ 0x80000100 + i ∧ 0x80000100 + i < 0x80000100 + 22 := by omega
        dsimp only [e, nvCpu, nvMem]
        rw [hadd]; simp only [hc0, hc1, and_self, ↓reduceIte, Nat.add_sub_cancel_left]
        dsimp only [nvC1Bytes]; exact list_ofFn_get! _ i hi,
      by unfold RAMWindow; rw [hnvC3Base]; omega, by decide,
      fun j hj => decide_eq_true (by
        unfold RAMWindow
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, hnvC3Base,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        omega),
      fun q hq => by
        unfold Within at hq; rw [hnvC3Base] at hq
        refine ⟨decide_eq_true (by unfold RAMWindow; omega), ?_, ?_, ?_, ?_⟩
        · simp only [e, stack, hnvReg2, hnvSp]; omega
        · simp only [e, image, Within, hnvBase, hBytesLen]; omega
        · unfold Within; rw [hnvC1Base]; omega
        · simp only [e, canWritePred, decide_eq_true_eq]
          intro ⟨_, h⟩
          have h0 := (h 0 (by omega)).2.2.2
          simp only [BitVec.add_zero] at h0
          apply h0; unfold Within; rw [hnvC3Base]; omega,
      fun i hi => by
        rw [hC3BytesLen] at hi
        have hadd : (nvC3Base + BitVec.ofNat 64 i).toNat = 0x80000300 + i := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, hnvC3Base]
          simp [show (0x80000300 : Nat) + i < 2 ^ 64 by omega]
        have hc0 : ¬(0x80000000 ≤ 0x80000300 + i ∧ 0x80000300 + i < 0x80000000 + 40) := by omega
        have hc1 : ¬(0x80000100 ≤ 0x80000300 + i ∧ 0x80000300 + i < 0x80000100 + 22) := by omega
        have hc2 : ¬(0x80000200 ≤ 0x80000300 + i ∧ 0x80000300 + i < 0x80000200 + 20) := by omega
        have hc3 : 0x80000300 ≤ 0x80000300 + i ∧ 0x80000300 + i < 0x80000300 + 10 := by omega
        dsimp only [e, nvCpu, nvMem]
        rw [hadd]; simp only [hc0, hc1, hc2, hc3, and_self, ↓reduceIte, Nat.add_sub_cancel_left]
        dsimp only [nvC3Bytes]; exact list_ofFn_get! _ i hi,
      by unfold RAMWindow; rw [hnvC2Base]; omega, by decide,
      fun j hj => decide_eq_true (by
        unfold RAMWindow
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, hnvC2Base,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        omega),
      fun q hq => by
        unfold Within at hq; rw [hnvC2Base] at hq
        refine ⟨decide_eq_true (by unfold RAMWindow; omega), ?_, ?_, ?_⟩
        · simp only [e, stack, hnvReg2, hnvSp]; omega
        · simp only [e, image, Within, hnvBase, hBytesLen]; omega
        · simp only [e, canWritePred, decide_eq_true_eq]
          intro ⟨_, h⟩
          have h0 := (h 0 (by omega)).2.2.1
          simp only [BitVec.add_zero] at h0
          apply h0; unfold Within; rw [hnvC2Base]; omega,
      fun i hi => by
        have hadd : (nvC2Base + BitVec.ofNat 64 i).toNat = 0x80000200 + i := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, hnvC2Base]
          simp [show (0x80000200 : Nat) + i < 2 ^ 64 by omega]
        have hc0 : ¬(0x80000000 ≤ 0x80000200 + i ∧ 0x80000200 + i < 0x80000000 + 40) := by omega
        have hc1 : ¬(0x80000100 ≤ 0x80000200 + i ∧ 0x80000200 + i < 0x80000100 + 22) := by omega
        have hc2 : 0x80000200 ≤ 0x80000200 + i ∧ 0x80000200 + i < 0x80000200 + 20 := by omega
        dsimp only [e, nvCpu, nvMem]
        rw [hadd]; simp only [hc0, hc1, hc2, and_self, ↓reduceIte, Nat.add_sub_cancel_left]
        dsimp only [nvC2Bytes]; exact list_ofFn_get! _ i hi⟩
  refine ⟨e, nvMem, nvArgs, ?_, ⟨⟨⟨.mainnet, hpr⟩, ?_⟩, hpr⟩⟩
  · unfold spec GetPreviousEpoch.spec entry
    simp only [nvArgs, GetCurrentEpoch.beaconStateMinBytes]
    unfold Fits Apart; decide
  · refine {
      board := nvSail_board
      view := nvSail_view
      placed := hPlaced
      imageRead := fun q him => decide_eq_true (by
        simp only [Within, hBytesLen] at him
        rw [hnvBase] at him
        unfold RAMWindow; omega)
      memory := fun _ => rfl
      pc := rfl
      argCount := by decide
      argRegs := fun i hi => by
        simp only [argsList, List.length_cons, List.length_nil] at hi
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> rfl
      argFit := fun x hx => by
        simp only [argsList, List.mem_cons, List.not_mem_nil, or_false, nvArgs] at hx
        rcases hx with rfl | rfl <;> omega
      spAligned := by rw [hnvReg2, hnvSp]
      stackBound := rfl
      stackRAM := by rw [hnvReg2, hnvSp]; decide
      raEven := by decide
      stackApart := fun q hst => by
        simp only [e, stack, hnvReg2, spec, GetPreviousEpoch.spec,
          GetPreviousEpoch.readable, GetPreviousEpoch.writable, Within, nvArgs,
          image, hBytesLen, GetCurrentEpoch.beaconStateMinBytes] at hst ⊢
        rw [hnvSp] at hst; rw [hnvBase]; omega
      dataApart := fun q hw him => by
        simp only [spec, GetPreviousEpoch.spec, GetPreviousEpoch.writable, Within, nvArgs,
          image, e, hBytesLen] at hw him
        rw [hnvBase] at him; omega
      stackPerm := fun q hst => by
        simp only [e, stack, hnvReg2] at hst
        rw [hnvSp] at hst
        refine ⟨decide_eq_true (by unfold RAMWindow; omega), decide_eq_true ⟨by unfold RAMWindow; omega, fun k hk => ?_⟩⟩
        unfold Within
        have hpk : (q + BitVec.ofNat 64 k).toNat = q.toNat + k := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hpk, hnvBase, hnvC1Base, hnvC2Base, hnvC3Base]; omega
      readPerm := fun q hr => by
        simp only [spec, GetPreviousEpoch.spec, GetPreviousEpoch.readable, Within, nvArgs,
          GetCurrentEpoch.beaconStateMinBytes] at hr
        exact decide_eq_true (by unfold RAMWindow; omega)
      writePerm := fun q hw => by
        simp only [spec, GetPreviousEpoch.spec, GetPreviousEpoch.writable, Within, nvArgs] at hw
        refine ⟨decide_eq_true (by unfold RAMWindow; omega), decide_eq_true ⟨by unfold RAMWindow; omega, fun k hk => ?_⟩⟩
        unfold Within
        have hpk : (q + BitVec.ofNat 64 k).toNat = q.toNat + k := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hpk, hnvBase, hnvC1Base, hnvC2Base, hnvC3Base]; omega }

end Witness

end Lantern.RISCV64.lantern_get_previous_epoch
end
