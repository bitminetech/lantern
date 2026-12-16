import LanternReference.IntegerSquareroot
import LanternModels.ARM64.lantern_integer_squarerootImage
import LanternProofs.ARM64.Contract
import LanternProofs.ARM64.Helpers

/-!
Formal verification of `lantern_integer_squareroot` on ARM64 across all
presets (`mainnet`, `minimal`) and forks (`phase0`..`gloas`).

Proves all 7 `ARCHITECTURE.md` §8 guarantees via `spec.Equal .arm64 stepBound machine`,
`spec.PublicTrace machine`, and `nonVacuity`, with zero `sorry` and zero custom axioms.
-/
namespace Lantern.ARM64.lantern_integer_squareroot

open Arm64
open Lantern.Models
open Lantern.Models.ARM64
open Lantern.Models.ARM64.lantern_integer_squareroot
open Lantern.Proofs.ARM64.Contract
open Lantern.Proofs.ARM64.Helpers
open Lantern.Reference
open Lantern.Reference.IntegerSquareroot

def stepBound (_m : Lantern.Reference.Memory) (_a : Args) : Nat := 459

def callTarget (i : Arm64.Instr) (s : Arm64.State) : Option (BitVec 64) :=
  match i with
  | .bl imm => some (s.pc + imm)
  | .blr rn => some (s.readReg64 rn)
  | _ => none

def mkEv (i : Arm64.Instr) (s : Arm64.State) : Event :=
  { pc := s.pc, low := s.sp, accesses := Lantern.Models.ARM64.dataAccesses i s, target := callTarget i s }

def HasImage (e : Env) (_v : Variant) : Prop :=
  e.textBytes = 80 ∧
  e.entryOffset = 0 ∧
  e.prog.base = e.base ∧
  e.prog.code = words0.toList.flatMap Arm64.Program.wordToBytesLE ∧
  (∀ off, off ∈ List.map (4 * ·) (List.range 20) → e.prog.externAt? (e.base + BitVec.ofNat 64 off) = none) ∧
  e.mkEvent = mkEv

def fixEnv (e : Env) : Prop :=
  ∃ v ∈ variants, HasImage e v

def machine : Lantern.Contract.Machine Args :=
  Lantern.Proofs.ARM64.Contract.machine spec argList fixEnv

/-! ## Concrete instructions (`words0`) -/

def inst0 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 2#5) (.Offset (.gpr 0#5) 0#64)
def inst1 : Arm64.Instr := .addSubImm .W64 .ADDS .xzr (.gpr 2#5) 1#12 false
def inst2 : Arm64.Instr := .bCond .NE 0x14#64
def inst3 : Arm64.Instr := .logicalImm .W64 .ORR (.gpr 3#5) .xzr 0xffffffff#64
def inst4 : Arm64.Instr := .str .X64 (.gpr 3#5) (.Offset (.gpr 1#5) 0#64)
def inst5 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0
def inst6 : Arm64.Instr := .ret (.gpr 30#5)
def inst7 : Arm64.Instr := .logicalShift .W64 .ORR (.gpr 3#5) .xzr (.gpr 2#5) .LSL 0
def inst8 : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 4#5) (.gpr 2#5) 1#12 false
def inst9 : Arm64.Instr := .bitfield .W64 .UBFM (.gpr 4#5) (.gpr 4#5) 1 63
def inst10 : Arm64.Instr := .addSubShift .W64 .SUBS .xzr (.gpr 4#5) (.gpr 3#5) .LSL 0
def inst11 : Arm64.Instr := .bCond .CS 0x18#64
def inst12 : Arm64.Instr := .logicalShift .W64 .ORR (.gpr 3#5) .xzr (.gpr 4#5) .LSL 0
def inst13 : Arm64.Instr := .dataProc2 .W64 .UDIV (.gpr 5#5) (.gpr 2#5) (.gpr 3#5)
def inst14 : Arm64.Instr := .addSubShift .W64 .ADD (.gpr 5#5) (.gpr 3#5) (.gpr 5#5) .LSL 0
def inst15 : Arm64.Instr := .bitfield .W64 .UBFM (.gpr 4#5) (.gpr 5#5) 1 63
def inst16 : Arm64.Instr := .b 0xffffffffffffffe8#64
def inst17 : Arm64.Instr := inst4
def inst18 : Arm64.Instr := inst5
def inst19 : Arm64.Instr := inst6

def instrAt : Nat → Option Arm64.Instr
  | 0 => some inst0 | 1 => some inst1 | 2 => some inst2 | 3 => some inst3
  | 4 => some inst4 | 5 => some inst5 | 6 => some inst6 | 7 => some inst7
  | 8 => some inst8 | 9 => some inst9 | 10 => some inst10 | 11 => some inst11
  | 12 => some inst12 | 13 => some inst13 | 14 => some inst14 | 15 => some inst15
  | 16 => some inst16 | 17 => some inst17 | 18 => some inst18 | 19 => some inst19
  | _ => none

private theorem decode_word_at (idx : Nat) (hidx : idx < 20) :
    Arm64.decode (words0[idx]!) = instrAt idx := by
  rcases (by omega :
    idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 ∨
    idx = 5 ∨ idx = 6 ∨ idx = 7 ∨ idx = 8 ∨ idx = 9 ∨
    idx = 10 ∨ idx = 11 ∨ idx = 12 ∨ idx = 13 ∨ idx = 14 ∨
    idx = 15 ∨ idx = 16 ∨ idx = 17 ∨ idx = 18 ∨ idx = 19) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  decide

/-! ## BitVec / memory / register / fetch helpers -/

private def addr (n : Nat) : BitVec 64 := BitVec.ofNat 64 n

private theorem bitvec_add_assoc_nat (a : BitVec 64) (x y : Nat) :
    a + BitVec.ofNat 64 x + BitVec.ofNat 64 y = a + BitVec.ofNat 64 (x + y) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem read8_write8_eq (m : Arm64.Memory) (a : BitVec 64) (v : BitVec 8) :
    (m.write8 a v).read8 a = v := by
  simp [Arm64.Memory.write8, Arm64.Memory.read8]

private theorem read8_write8_ne (m : Arm64.Memory) (a p : BitVec 64) (v : BitVec 8) (h : p ≠ a) :
    (m.write8 a v).read8 p = m.read8 p := by
  simp [Arm64.Memory.write8, Arm64.Memory.read8, h]

private theorem perm_write8_eq (m : Arm64.Memory) (a p : BitVec 64) (v : BitVec 8) :
    (m.write8 a v).perm p = m.perm p := by
  by_cases ha : p = a
  · subst ha
    simp only [Arm64.Memory.write8, Arm64.Memory.perm, Arm64.Memory.rawPerm, ↓reduceIte]
    cases hc : m.cells p with
    | none => simp
    | some cell => rcases cell with ⟨op, b⟩; cases op <;> simp [Arm64.Perm.rwx]
  · simp [Arm64.Memory.write8, Arm64.Memory.perm, ha]

private theorem perm_write64 (m : Arm64.Memory) (a p v : BitVec 64) :
    (m.write64 a v).perm p = m.perm p := by
  simp only [Arm64.Memory.write64, perm_write8_eq]

private theorem isLazyFree_write8 (m : Arm64.Memory) (a p : BitVec 64) (v : BitVec 8)
    (h : m.isLazyFree p = false) :
    (m.write8 a v).isLazyFree p = false := by
  by_cases ha : p = a
  · subst ha
    simp only [Arm64.Memory.write8, Arm64.Memory.isLazyFree, Arm64.Memory.rawPerm, ↓reduceIte]
    cases hc : m.cells p with
    | none => simp
    | some cell => rcases cell with ⟨op, b⟩; cases op <;> simp
  · simp [Arm64.Memory.write8, Arm64.Memory.isLazyFree, ha]; exact h

private theorem isLazyFree_write64 (m : Arm64.Memory) (a p v : BitVec 64) (h : m.isLazyFree p = false) :
    (m.write64 a v).isLazyFree p = false := by
  simp only [Arm64.Memory.write64]
  repeat apply isLazyFree_write8
  exact h

private theorem ne_of_not_within64 {a p : BitVec 64} {n k : Nat} (hnot : ¬Within a.toNat n p)
    (hk : k < n) (ha : a.toNat + n ≤ 2 ^ 64) : p ≠ a + BitVec.ofNat 64 k := by
  intro heq
  apply hnot
  unfold Within
  rw [heq, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : a.toNat + k < 2 ^ 64)]
  omega

private theorem read8_write64_outside (m : Arm64.Memory) (a : Nat) (v : BitVec 64) (p : BitVec 64)
    (hfit : Fits a 8) (hnot : ¬Within a 8 p) :
    (m.write64 (addr a) v).read8 p = m.read8 p := by
  have ha : (addr a).toNat = a := by
    simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show a < 2 ^ 64 by unfold Fits at hfit; omega)]
  have hfit' : (addr a).toNat + 8 ≤ 2 ^ 64 := by rw [ha]; exact hfit
  have hnot' : ¬Within (addr a).toNat 8 p := by rw [ha]; exact hnot
  have n := fun k (hk : k < 8) => ne_of_not_within64 hnot' hk hfit'
  simp only [Arm64.Memory.write64]
  rw [read8_write8_ne _ _ _ _ (n 7 (by omega)),
    read8_write8_ne _ _ _ _ (n 6 (by omega)),
    read8_write8_ne _ _ _ _ (n 5 (by omega)),
    read8_write8_ne _ _ _ _ (n 4 (by omega)),
    read8_write8_ne _ _ _ _ (n 3 (by omega)),
    read8_write8_ne _ _ _ _ (n 2 (by omega)),
    read8_write8_ne _ _ _ _ (n 1 (by omega)),
    read8_write8_ne _ _ _ _ (n 0 (by omega))]

private theorem read8_write64_at (m : Arm64.Memory) (a v : BitVec 64) (k : Nat) (hk : k < 8) :
    (m.write64 a v).read8 (a + BitVec.ofNat 64 k) = v.extractLsb' (8 * k) 8 := by
  have ne : ∀ i j : Nat, i < 8 → j < 8 → i ≠ j → a + BitVec.ofNat 64 i ≠ a + BitVec.ofNat 64 j := by
    intro i j hi hj hij heq
    have h1 := congrArg BitVec.toNat ((BitVec.add_right_inj a).mp heq)
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)] at h1
    exact hij h1
  simp only [Arm64.Memory.write64]
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [read8_write8_ne _ _ _ _ (ne 0 7 (by omega) (by omega) (by omega)),
      read8_write8_ne _ _ _ _ (ne 0 6 (by omega) (by omega) (by omega)),
      read8_write8_ne _ _ _ _ (ne 0 5 (by omega) (by omega) (by omega)),
      read8_write8_ne _ _ _ _ (ne 0 4 (by omega) (by omega) (by omega)),
      read8_write8_ne _ _ _ _ (ne 0 3 (by omega) (by omega) (by omega)),
      read8_write8_ne _ _ _ _ (ne 0 2 (by omega) (by omega) (by omega)),
      read8_write8_ne _ _ _ _ (ne 0 1 (by omega) (by omega) (by omega)),
      read8_write8_eq]
  · rw [read8_write8_ne _ _ _ _ (ne 1 7 (by omega) (by omega) (by omega)),
      read8_write8_ne _ _ _ _ (ne 1 6 (by omega) (by omega) (by omega)),
      read8_write8_ne _ _ _ _ (ne 1 5 (by omega) (by omega) (by omega)),
      read8_write8_ne _ _ _ _ (ne 1 4 (by omega) (by omega) (by omega)),
      read8_write8_ne _ _ _ _ (ne 1 3 (by omega) (by omega) (by omega)),
      read8_write8_ne _ _ _ _ (ne 1 2 (by omega) (by omega) (by omega)),
      read8_write8_eq]
  · rw [read8_write8_ne _ _ _ _ (ne 2 7 (by omega) (by omega) (by omega)),
      read8_write8_ne _ _ _ _ (ne 2 6 (by omega) (by omega) (by omega)),
      read8_write8_ne _ _ _ _ (ne 2 5 (by omega) (by omega) (by omega)),
      read8_write8_ne _ _ _ _ (ne 2 4 (by omega) (by omega) (by omega)),
      read8_write8_ne _ _ _ _ (ne 2 3 (by omega) (by omega) (by omega)),
      read8_write8_eq]
  · rw [read8_write8_ne _ _ _ _ (ne 3 7 (by omega) (by omega) (by omega)),
      read8_write8_ne _ _ _ _ (ne 3 6 (by omega) (by omega) (by omega)),
      read8_write8_ne _ _ _ _ (ne 3 5 (by omega) (by omega) (by omega)),
      read8_write8_ne _ _ _ _ (ne 3 4 (by omega) (by omega) (by omega)),
      read8_write8_eq]
  · rw [read8_write8_ne _ _ _ _ (ne 4 7 (by omega) (by omega) (by omega)),
      read8_write8_ne _ _ _ _ (ne 4 6 (by omega) (by omega) (by omega)),
      read8_write8_ne _ _ _ _ (ne 4 5 (by omega) (by omega) (by omega)),
      read8_write8_eq]
  · rw [read8_write8_ne _ _ _ _ (ne 5 7 (by omega) (by omega) (by omega)),
      read8_write8_ne _ _ _ _ (ne 5 6 (by omega) (by omega) (by omega)),
      read8_write8_eq]
  · rw [read8_write8_ne _ _ _ _ (ne 6 7 (by omega) (by omega) (by omega)),
      read8_write8_eq]
  · rw [read8_write8_eq]

private theorem readLE_read64 (m : Arm64.Memory) (a : Nat) (hfit : Fits a 8) :
    (m.read64 (addr a)).toNat = u64At (fun p => m.read8 p) a := by
  have h1 : ∀ k < 8, addr a + BitVec.ofNat 64 k = addr (a + k) := by
    intro k hk
    apply BitVec.eq_of_toNat_eq
    have ha : a + 8 ≤ 2 ^ 64 := hfit
    simp only [addr, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : a < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : a + k < 2 ^ 64)]
  simp only [Arm64.Memory.read64,
    h1 0 (by omega), h1 1 (by omega), h1 2 (by omega), h1 3 (by omega),
    h1 4 (by omega), h1 5 (by omega), h1 6 (by omega), h1 7 (by omega)]
  have hlt : ∀ b : BitVec 8, b.toNat < 256 := fun b => b.isLt
  have hb0 := hlt (m.read8 (addr (a + 0)))
  have hb1 := hlt (m.read8 (addr (a + 1)))
  have hb2 := hlt (m.read8 (addr (a + 2)))
  have hb3 := hlt (m.read8 (addr (a + 3)))
  have hb4 := hlt (m.read8 (addr (a + 4)))
  have hb5 := hlt (m.read8 (addr (a + 5)))
  have hb6 := hlt (m.read8 (addr (a + 6)))
  have hb7 := hlt (m.read8 (addr (a + 7)))
  have hor : ∀ x y : Nat, y < 256 → (x <<< 8) ||| y = 256 * x + y := by
    intro x y hy
    rw [Nat.shiftLeft_eq]
    rw [show x * 2 ^ 8 = 256 * x by omega]
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_or]
    by_cases hk : k < 8
    · have h256 : (256 : Nat) = 2 ^ (8 - k) * 2 ^ k := by
        rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
      have heq8k : 8 - k = (8 - k - 1) + 1 := by omega
      have hpow : 2 ^ (8 - k) = 2 * 2 ^ (8 - k - 1) := by
        calc 2 ^ (8 - k) = 2 ^ ((8 - k - 1) + 1) := congrArg (2 ^ ·) heq8k
          _ = 2 ^ (8 - k - 1) * 2 := Nat.pow_succ _ _
          _ = 2 * 2 ^ (8 - k - 1) := Nat.mul_comm _ _
      have h256x : 256 * x = (2 ^ (8 - k) * x) * 2 ^ k := by
        rw [h256]; exact Nat.mul_right_comm _ _ _
      have hd : 256 * x / 2 ^ k = 2 * (2 ^ (8 - k - 1) * x) := by
        rw [h256x, Nat.mul_div_cancel _ (Nat.pow_pos (by decide)), hpow, Nat.mul_assoc]
      have h0 : (256 * x).testBit k = false := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hd]
        simp [Nat.mul_mod_right]
      have h1 : (256 * x + y).testBit k = y.testBit k := by
        rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
        have hadd : 256 * x + y = y + (2 * (2 ^ (8 - k - 1) * x)) * 2 ^ k := by
          calc 256 * x + y = y + 256 * x := Nat.add_comm _ _
            _ = y + (2 ^ (8 - k) * x) * 2 ^ k := by rw [h256x]
            _ = y + ((2 * 2 ^ (8 - k - 1)) * x) * 2 ^ k := by rw [hpow]
            _ = y + (2 * (2 ^ (8 - k - 1) * x)) * 2 ^ k := by rw [Nat.mul_assoc 2 _ x]
        rw [hadd, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide))]
        simp [Nat.add_mul_mod_self_left]
      rw [h0, h1, Bool.false_or]
    · have hy8 : y < 2 ^ 8 := by omega
      have hpow_le : 2 ^ 8 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
      have hlt : y < 2 ^ k := Nat.lt_of_lt_of_le hy8 hpow_le
      have hyk : y.testBit k = false := Nat.testBit_lt_two_pow hlt
      have h8k : 2 ^ k = 2 ^ 8 * 2 ^ (k - 8) := by
        rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
      have hdiv0 : 256 * x / 2 ^ k = x / 2 ^ (k - 8) := by
        rw [h8k, show (256 : Nat) = 2 ^ 8 by decide, Nat.mul_div_mul_left _ _ (by decide)]
      have hd : (256 * x + y) / 2 ^ k = (256 * x) / 2 ^ k := by
        have hx0 : 256 * x = 2 ^ k * (x / 2 ^ (k - 8)) + 2 ^ 8 * (x % 2 ^ (k - 8)) := by
          have := (Nat.div_add_mod x (2 ^ (k - 8))).symm
          calc 256 * x = 2 ^ 8 * x := rfl
            _ = 2 ^ 8 * (2 ^ (k - 8) * (x / 2 ^ (k - 8)) + x % 2 ^ (k - 8)) := by rw [← this]
            _ = (2 ^ 8 * 2 ^ (k - 8)) * (x / 2 ^ (k - 8)) + 2 ^ 8 * (x % 2 ^ (k - 8)) := by
                rw [Nat.mul_add, Nat.mul_assoc]
            _ = 2 ^ k * (x / 2 ^ (k - 8)) + 2 ^ 8 * (x % 2 ^ (k - 8)) := by rw [← h8k]
        have hsum : 2 ^ 8 * (x % 2 ^ (k - 8)) + y < 2 ^ k := by
          have hm : x % 2 ^ (k - 8) < 2 ^ (k - 8) := Nat.mod_lt _ (Nat.pow_pos (by decide))
          have h1' : 2 ^ 8 * (x % 2 ^ (k - 8)) ≤ 2 ^ 8 * (2 ^ (k - 8) - 1) :=
            Nat.mul_le_mul_left _ (by omega)
          have h2' : 2 ^ 8 * (2 ^ (k - 8) - 1) + 256 = 2 ^ k := by
            have hp : 1 ≤ 2 ^ (k - 8) := Nat.pow_pos (by decide)
            rw [Nat.mul_sub_left_distrib, Nat.mul_one, ← h8k]
            omega
          omega
        have hxy : 256 * x + y = (2 ^ 8 * (x % 2 ^ (k - 8)) + y) + (x / 2 ^ (k - 8)) * 2 ^ k := by
          rw [hx0, Nat.mul_comm (2 ^ k)]; omega
        rw [hxy, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt hsum, Nat.zero_add, hdiv0]
      have h1 : (256 * x + y).testBit k = (256 * x).testBit k := by
        rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, hd]
      rw [hyk, Bool.or_false, h1]
  dsimp only [addr] at hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7
  simp only [u64At, readLE, byteAt, addr, Lantern.Reference.addr,
    BitVec.toNat_append, UInt8.toNat, Nat.add_zero]
  rw [show a + 1 + 1 = a + 2 from rfl,
    show a + 2 + 1 = a + 3 from rfl,
    show a + 3 + 1 = a + 4 from rfl,
    show a + 4 + 1 = a + 5 from rfl,
    show a + 5 + 1 = a + 6 from rfl,
    show a + 6 + 1 = a + 7 from rfl,
    show BitVec.ofNat 64 a = BitVec.ofNat 64 (a + 0) from rfl,
    hor _ _ hb6, hor _ _ hb5, hor _ _ hb4, hor _ _ hb3, hor _ _ hb2, hor _ _ hb1, hor _ _ hb0]
  omega

private theorem readLE_write64 (m : Arm64.Memory) (a : Nat) (v : BitVec 64) (hfit : Fits a 8) :
    u64At (fun p => (m.write64 (addr a) v).read8 p) a = v.toNat := by
  rw [← readLE_read64 (m.write64 (addr a) v) a hfit]
  have h64 : (m.write64 (addr a) v).read64 (addr a) = v := by
    simp only [Arm64.Memory.read64]
    rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl, read8_write64_at _ _ _ 0 (by omega),
      show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, read8_write64_at _ _ _ 1 (by omega),
      show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, read8_write64_at _ _ _ 2 (by omega),
      show (3#64 : BitVec 64) = BitVec.ofNat 64 3 from rfl, read8_write64_at _ _ _ 3 (by omega),
      show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, read8_write64_at _ _ _ 4 (by omega),
      show (5#64 : BitVec 64) = BitVec.ofNat 64 5 from rfl, read8_write64_at _ _ _ 5 (by omega),
      show (6#64 : BitVec 64) = BitVec.ofNat 64 6 from rfl, read8_write64_at _ _ _ 6 (by omega),
      show (7#64 : BitVec 64) = BitVec.ofNat 64 7 from rfl, read8_write64_at _ _ _ 7 (by omega)]
    apply BitVec.eq_of_getElem_eq
    intro i hi
    simp only [BitVec.getElem_append, BitVec.getElem_extractLsb']
    by_cases h0 : i < 8
    · simp [h0, BitVec.getLsbD_eq_getElem, hi]
    · by_cases h1 : i - 8 < 8
      · simp [h0, h1, show 8 * 1 + (i - 8) = i by omega, BitVec.getLsbD_eq_getElem, hi]
      · by_cases h2 : i - 8 - 8 < 8
        · simp [h0, h1, h2, show 8 * 2 + (i - 8 - 8) = i by omega, BitVec.getLsbD_eq_getElem, hi]
        · by_cases h3 : i - 8 - 8 - 8 < 8
          · simp [h0, h1, h2, h3, show 8 * 3 + (i - 8 - 8 - 8) = i by omega, BitVec.getLsbD_eq_getElem, hi]
          · by_cases h4 : i - 8 - 8 - 8 - 8 < 8
            · simp [h0, h1, h2, h3, h4, show 8 * 4 + (i - 8 - 8 - 8 - 8) = i by omega, BitVec.getLsbD_eq_getElem, hi]
            · by_cases h5 : i - 8 - 8 - 8 - 8 - 8 < 8
              · simp [h0, h1, h2, h3, h4, h5, show 8 * 5 + (i - 8 - 8 - 8 - 8 - 8) = i by omega, BitVec.getLsbD_eq_getElem, hi]
              · by_cases h6 : i - 8 - 8 - 8 - 8 - 8 - 8 < 8
                · simp [h0, h1, h2, h3, h4, h5, h6, show 8 * 6 + (i - 8 - 8 - 8 - 8 - 8 - 8) = i by omega, BitVec.getLsbD_eq_getElem, hi]
                · simp [h0, h1, h2, h3, h4, h5, h6, show 8 * 7 + (i - 8 - 8 - 8 - 8 - 8 - 8 - 8) = i by omega, BitVec.getLsbD_eq_getElem, hi]
  rw [h64]


private theorem canRead_8_of_bytes (m : Arm64.Memory) (ea : BitVec 64)
    (h : ∀ k < 8, m.canRead (ea + BitVec.ofNat 64 k) 1 = true) :
    m.canRead ea 8 = true := by
  have hk : ∀ k < 8, (m.perm (ea + BitVec.ofNat 64 k)).r = true ∧ m.isLazyFree (ea + BitVec.ofNat 64 k) = false := by
    intro k hlt
    have hk1 := h k hlt
    simp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
      Bool.and_true, Bool.and_eq_true, Bool.not_eq_true'] at hk1
    exact hk1
  have h0 := hk 0 (by omega); have h1 := hk 1 (by omega)
  have h2 := hk 2 (by omega); have h3 := hk 3 (by omega)
  have h4 := hk 4 (by omega); have h5 := hk 5 (by omega)
  have h6 := hk 6 (by omega); have h7 := hk 7 (by omega)
  have hadd : ∀ k, (ea + BitVec.ofNat 64 k) + 1#64 = ea + BitVec.ofNat 64 (k + 1) := by
    intro k; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  simp only [BitVec.add_zero] at h0
  simp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree, Bool.and_true]
  rw [show ea + 1#64 = ea + BitVec.ofNat 64 1 from rfl, hadd 1, hadd 2, hadd 3, hadd 4, hadd 5, hadd 6]
  simp [h0, h1, h2, h3, h4, h5, h6, h7]

private theorem canWrite_8_of_bytes (m : Arm64.Memory) (ea : BitVec 64)
    (h : ∀ k < 8, m.canWrite (ea + BitVec.ofNat 64 k) 1 = true) :
    m.canWrite ea 8 = true := by
  have hk : ∀ k < 8, (m.perm (ea + BitVec.ofNat 64 k)).w = true ∧ (m.perm (ea + BitVec.ofNat 64 k)).x = false := by
    intro k hlt
    have hk1 := h k hlt
    simp only [Arm64.Memory.canWrite, Arm64.Memory.allPerm, Bool.and_true,
      Bool.and_eq_true, Bool.not_eq_true'] at hk1
    exact hk1
  have h0 := hk 0 (by omega); have h1 := hk 1 (by omega)
  have h2 := hk 2 (by omega); have h3 := hk 3 (by omega)
  have h4 := hk 4 (by omega); have h5 := hk 5 (by omega)
  have h6 := hk 6 (by omega); have h7 := hk 7 (by omega)
  have hadd : ∀ k, (ea + BitVec.ofNat 64 k) + 1#64 = ea + BitVec.ofNat 64 (k + 1) := by
    intro k; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  simp only [BitVec.add_zero] at h0
  simp only [Arm64.Memory.canWrite, Arm64.Memory.allPerm, Bool.and_true]
  rw [show ea + 1#64 = ea + BitVec.ofNat 64 1 from rfl, hadd 1, hadd 2, hadd 3, hadd 4, hadd 5, hadd 6]
  simp [h0, h1, h2, h3, h4, h5, h6, h7]

private theorem readReg64_writeReg64_ne (s : Arm64.State) (i j : BitVec 5) (v : BitVec 64) (hne : j ≠ i) :
    (s.writeReg64 (.gpr i) v).readReg64 (.gpr j) = s.readReg64 (.gpr j) := by
  simp only [Arm64.State.readReg64, Arm64.State.writeReg64]
  by_cases hj31 : j = 31#5
  · subst hj31; simp
  · have hj31b : (j == 31#5) = false := beq_false_of_ne hj31
    simp only [hj31b, Bool.false_eq_true, ↓reduceIte]
    by_cases hi31 : i = 31#5
    · subst hi31; simp
    · have hi31b : (i == 31#5) = false := beq_false_of_ne hi31
      simp only [hi31b, Bool.false_eq_true, ↓reduceIte, Arm64.RegFile.write, Arm64.RegFile.read]
      simp [hne]

private theorem readReg64_writeReg64_eq (s : Arm64.State) (i : BitVec 5) (v : BitVec 64) (hi : i ≠ 31#5) :
    (s.writeReg64 (.gpr i) v).readReg64 (.gpr i) = v := by
  have hi31b : (i == 31#5) = false := beq_false_of_ne hi
  simp [Arm64.State.readReg64, Arm64.State.writeReg64, hi31b, Arm64.RegFile.write, Arm64.RegFile.read]

private theorem gpr_nat_ne (k m : Nat) (hk : k < 32) (hm : m < 32) (hne : k ≠ m) :
    BitVec.ofNat 5 k ≠ BitVec.ofNat 5 m := by
  intro heq
  have h1 := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32),
    Nat.mod_eq_of_lt (by omega : m < 32)] at h1
  exact hne h1

private theorem codeLoaded_fetchMem {e : Env} {m : Arm64.Memory} (hcl : e.prog.CodeLoaded m)
    (himg : e.prog.base = e.base ∧
      e.prog.code = words0.toList.flatMap Arm64.Program.wordToBytesLE ∧
      (∀ off, off ∈ List.map (4 * ·) (List.range 20) → e.prog.externAt? (e.base + BitVec.ofNat 64 off) = none))
    {idx : Nat} (hidx : idx < 20) :
    e.prog.fetchMem m (e.base + BitVec.ofNat 64 (4 * idx)) = Arm64.decode (words0[idx]!) := by
  rw [Arm64.Program.CodeLoaded] at hcl
  rcases hcl with ⟨hbase4, hnoWrap, hbytes⟩
  rw [himg.1] at hbase4
  rw [himg.1, himg.2.1] at hnoWrap hbytes
  have hlen : (words0.toList.flatMap Arm64.Program.wordToBytesLE).length = 80 := by decide
  have hext : e.prog.externAt? (e.base + BitVec.ofNat 64 (4 * idx)) = none := by
    apply himg.2.2 (4 * idx)
    exact List.mem_map.mpr ⟨idx, List.mem_range.mpr hidx, rfl⟩
  have hpc_nat : (e.base + BitVec.ofNat 64 (4 * idx)).toNat = e.base.toNat + 4 * idx := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 4 * idx < 2 ^ 64),
      Nat.mod_eq_of_lt (by rw [hlen] at hnoWrap; omega)]
  have halign : (e.base + BitVec.ofNat 64 (4 * idx)).toNat % 4 = 0 := by
    rw [hpc_nat]; omega
  have hcell : ∀ k < 4,
      m.read8 (e.base + BitVec.ofNat 64 (4 * idx) + BitVec.ofNat 64 k) =
        (words0.toList.flatMap Arm64.Program.wordToBytesLE)[4 * idx + k]! ∧
      m.perm (e.base + BitVec.ofNat 64 (4 * idx) + BitVec.ofNat 64 k) = some Arm64.Perm.rx := by
    intro k hk
    rw [bitvec_add_assoc_nat]
    have hlt : 4 * idx + k < (words0.toList.flatMap Arm64.Program.wordToBytesLE).length := by
      rw [hlen]; omega
    have hbi := hbytes (4 * idx + k) hlt
    exact ⟨hbi.1.trans (getElem!_pos (words0.toList.flatMap Arm64.Program.wordToBytesLE) (4 * idx + k) hlt).symm, hbi.2.1⟩
  have hexec : m.canExec (e.base + BitVec.ofNat 64 (4 * idx)) 4 = true := by
    have c0 := (hcell 0 (by omega)).2
    simp only [BitVec.add_zero] at c0
    have c1 := (hcell 1 (by omega)).2
    have c2 := (hcell 2 (by omega)).2
    have c3 := (hcell 3 (by omega)).2
    simp only [Arm64.Memory.canExec, Arm64.Memory.allPerm, Bool.and_true]
    rw [show e.base + BitVec.ofNat 64 (4 * idx) + 1#64 = e.base + BitVec.ofNat 64 (4 * idx) + BitVec.ofNat 64 1 from rfl,
      bitvec_add_assoc_nat _ 1 1, bitvec_add_assoc_nat _ 2 1]
    simp [c0, c1, c2, c3, Arm64.Perm.rx]
  have hread32 : m.read32 (e.base + BitVec.ofNat 64 (4 * idx)) = words0[idx]! := by
    have r0 := (hcell 0 (by omega)).1
    simp only [BitVec.add_zero] at r0
    have r1 := (hcell 1 (by omega)).1
    have r2 := (hcell 2 (by omega)).1
    have r3 := (hcell 3 (by omega)).1
    simp only [Arm64.Memory.read32, BitVec.add_zero, r0, r1, r2, r3]
    have hidx_len : idx < words0.toList.length := by change idx < 20; exact hidx
    have hcb := ofWords_code_bytes e.base words0.toList idx hidx_len
    simp only [Arm64.Program.ofWords] at hcb
    have hwl : words0.toList[idx]! = words0[idx]! := by
      rw [getElem!_pos words0.toList idx hidx_len,
        getElem!_pos words0 idx (by change idx < 20; exact hidx)]
      rfl
    exact hcb.trans hwl
  simp only [Arm64.Program.fetchMem, hext, Option.isSome_none, halign, hexec, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false, hread32]

private theorem codeLoaded_write64_outside {e : Env} {m : Arm64.Memory} (hcl : e.prog.CodeLoaded m)
    (himg_base : e.prog.base = e.base) (htb : e.textBytes = e.prog.code.length)
    (a : Nat) (v : BitVec 64) (hfit : Fits a 8)
    (hapart : ∀ p, Within a 8 p → ¬image e p) :
    e.prog.CodeLoaded (m.write64 (addr a) v) := by
  unfold Arm64.Program.CodeLoaded at hcl ⊢
  rcases hcl with ⟨hb, hn, hbytes⟩
  refine ⟨hb, hn, fun i hi => ?_⟩
  have hnot : ¬Within a 8 (e.prog.base + BitVec.ofNat 64 i) := by
    intro hw
    apply hapart _ hw
    unfold image Within
    have hlen_lt : e.prog.base.toNat + i < 2 ^ 64 := by omega
    rw [← himg_base, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
      Nat.mod_eq_of_lt hlen_lt, htb]
    omega
  obtain ⟨hr, hp, hl⟩ := hbytes i hi
  exact ⟨by rw [read8_write64_outside m a v _ hfit hnot, hr],
    by rw [perm_write64, hp],
    by rw [isLazyFree_write64 _ _ _ _ hl]⟩

private theorem cmp_cs_flag (x y : BitVec 64) :
    (AddWithCarry64 x (~~~y) true).2.c = decide (y.toNat ≤ x.toNat) := by
  unfold AddWithCarry64
  dsimp only
  change (1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).msb = decide (y.toNat ≤ x.toNat)
  rw [BitVec.msb_eq_decide]
  have hx := x.isLt
  have hy := y.isLt
  have hnot : (~~~y).toNat = 2 ^ 64 - 1 - y.toNat := by rw [BitVec.toNat_not]
  have hy65 : ((~~~y).setWidth 65).toNat = 2 ^ 64 - 1 - y.toNat := by
    rw [BitVec.toNat_setWidth, hnot, Nat.mod_eq_of_lt (by omega)]
  have hx65 : (x.setWidth 65).toNat = x.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  have hsum : (1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).toNat =
      1 + (2 ^ 64 - 1 - y.toNat + x.toNat) := by
    rw [BitVec.toNat_add, BitVec.toNat_add, hy65, hx65, show (1#65 : BitVec 65).toNat = 1 from rfl]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [hsum]
  by_cases hle : y.toNat ≤ x.toNat
  · simp [hle]; omega
  · simp [hle]; omega

private theorem cmn_ne_flag (x : BitVec 64) :
    ConditionHolds .NE (AddWithCarry64 x 1#64 false).2 = decide (x ≠ 0xffffffffffffffff#64) := by
  unfold ConditionHolds
  have hres : (AddWithCarry64 x 1#64 false).1 = x + 1#64 := addWithCarry64_false_res x 1#64
  have hz : (AddWithCarry64 x 1#64 false).2.z = ((AddWithCarry64 x 1#64 false).1 == 0#64) := rfl
  rw [hz, hres]
  by_cases hmax : x = 0xffffffffffffffff#64
  · subst hmax; decide
  · have hnz : x + 1#64 ≠ 0#64 := by intro heq; apply hmax; bv_omega
    simp [hnz, hmax]

/-! ## Common Epilogue & Newton Loop -/

private theorem writeReg_xzr (s : Arm64.State) (w : Width) (v : BitVec 64) :
    s.writeReg w .xzr v = s := by
  cases w <;> cases s <;> rfl

private theorem shiftVal_w64_lsl_0 (v : BitVec 64) :
    shiftVal .W64 v .LSL 0 = v := by
  simp [shiftVal, shift64]

private theorem evalBitfield_ubfm_1_63 (dst src : BitVec 64) :
    evalBitfield .W64 .UBFM dst src 1 63 = src >>> 1 := by
  simp [evalBitfield, show (Arm64.BitfieldOp.UBFM == Arm64.BitfieldOp.UBFM) = true from rfl]


def flatEvent (e : Env) (i : Nat) (xs : List DataAccess := []) : Event :=
  ⟨e.base + BitVec.ofNat 64 (4*i),e.state.sp,xs,none⟩

def finalEvents (e : Env) (a : Args) (i : Nat) : List Event :=
  [flatEvent e i [⟨true,addr a.out,8⟩],flatEvent e (i+1),flatEvent e (i+2)]

def loopEvents (e : Env) (a : Args) : Nat → List Event
  | 0 => [flatEvent e 10,flatEvent e 11] ++ finalEvents e a 17
  | n+1 => [flatEvent e 10,flatEvent e 11,flatEvent e 12,flatEvent e 13,
      flatEvent e 14,flatEvent e 15,flatEvent e 16] ++ loopEvents e a n

def rootEvents (e : Env) (a : Args) (n : Nat) : List Event :=
  [flatEvent e 0 [⟨false,addr a.n,8⟩],flatEvent e 1,flatEvent e 2] ++
  if n = 2^64-1 then [flatEvent e 3] ++ finalEvents e a 4
  else [flatEvent e 7,flatEvent e 8,flatEvent e 9] ++ loopEvents e a (newtonCount n n ((n+1)/2))

private theorem eval_str_ret (e : Env) (s : Arm64.State) (a : Args) (resVal : BitVec 64)
    (offStr : Nat) (hoff_lt : offStr + 2 < 20)
    (himg : e.prog.base = e.base ∧
      e.prog.code = words0.toList.flatMap Arm64.Program.wordToBytesLE ∧
      (∀ off, off ∈ List.map (4 * ·) (List.range 20) → e.prog.externAt? (e.base + BitVec.ofNat 64 off) = none))
    (htb : e.textBytes = 80) (hmk : e.mkEvent = mkEv)
    (hstr : instrAt offStr = some inst4)
    (hmov : instrAt (offStr + 1) = some inst5)
    (hret : instrAt (offStr + 2) = some inst6)
    (hrun : s.status = .Running)
    (hlod : e.prog.CodeLoaded s.mem)
    (hpc : s.pc = e.base + BitVec.ofNat 64 (4 * offStr))
    (hsp : s.sp = e.state.sp)
    (hx1 : s.readReg64 (.gpr 1#5) = addr a.out)
    (hx3 : s.readReg64 (.gpr 3#5) = resVal)
    (hsaved : ∀ k, 19 ≤ k → k ≤ 29 → s.readReg64 (argReg k) = e.state.readReg64 (argReg k))
    (hx18 : s.readReg64 (argReg 18) = e.state.readReg64 (argReg 18))
    (hx30 : s.readReg64 (.gpr 30#5) = ret e)
    (hcanW : s.mem.canWrite (addr a.out) 8 = true)
    (hfitOut : Fits a.out 8)
    (hapartOut : ∀ p, Within a.out 8 p → ¬image e p) :
    ∃ f evs,
      DWalk e.prog e.mkEvent 0 s f evs ∧
      evs = finalEvents e a offStr ∧
      evs.length = 3 ∧
      dataBytes e false evs = [] ∧
      dataBytes e true evs =
        (DataAccess.addresses ⟨true, addr a.out, 8⟩).filter
          (fun p => !decide (stack e p) && !decide (image e p)) ∧
      calls e evs = [] ∧
      stackUse e evs = 0 ∧
      f.mem = s.mem.write64 (addr a.out) resVal ∧
      f.pc = ret e ∧
      f.sp = e.state.sp ∧
      (∀ k, 19 ≤ k → k ≤ 29 → f.readReg64 (argReg k) = e.state.readReg64 (argReg k)) ∧
      f.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) ∧
      f.readReg64 (argReg 0) = 0#64 := by
  have hcode_len : e.prog.code.length = 80 := by rw [himg.2.1]; decide
  have hfStr : e.prog.fetchMem s.mem s.pc = some inst4 := by
    rw [hpc, codeLoaded_fetchMem hlod himg (by omega), decode_word_at _ (by omega), hstr]
  let s1 := e.prog.evalInst inst4 s
  have hs1_def : s1 = ((s.setMem (s.mem.write64 (addr a.out) resVal)).advancePC) := by
    dsimp only [s1, Arm64.Program.evalInst, inst4]
    simp [Arm64.execInstWithSvc, execStr, checkAddrSPAligned, checkRegSPAligned, Arm64.AddrMode.baseReg,
      evalAddrMode, hx1, hx3, hcanW, Arm64.Memory.writeSized, Arm64.MemWidth.bytes]
  have hs1_run : s1.status = .Running := by
    rw [hs1_def]; simp [Arm64.State.advancePC, Arm64.State.setMem, hrun]
  have hs1_mem : s1.mem = s.mem.write64 (addr a.out) resVal := by
    rw [hs1_def]; simp [Arm64.State.advancePC, Arm64.State.setMem]
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * (offStr + 1)) := by
    rw [hs1_def, Arm64.State.advancePC, Arm64.State.setMem]
    dsimp only; rw [hpc, bitvec_add_assoc_nat, show 4 * offStr + 4 = 4 * (offStr + 1) by omega]
  have hs1_sp : s1.sp = e.state.sp := by
    rw [hs1_def]; simp [Arm64.State.advancePC, Arm64.State.setMem, hsp]
  have hs1_keep : ∀ r, s1.readReg64 r = s.readReg64 r := fun r => by
    rw [hs1_def]; simp [Arm64.State.advancePC, Arm64.State.setMem, Arm64.State.readReg64]
  have hs1_loaded : e.prog.CodeLoaded s1.mem := by
    rw [hs1_mem]
    exact codeLoaded_write64_outside hlod himg.1 (by rw [htb, hcode_len])
      a.out resVal hfitOut hapartOut
  have hfMov : e.prog.fetchMem s1.mem s1.pc = some inst5 := by
    rw [hs1_pc, codeLoaded_fetchMem hs1_loaded himg (by omega), decode_word_at _ (by omega), hmov]
  let s2 := e.prog.evalInst inst5 s1
  have hs2_def : s2 = ((s1.writeReg .W64 (.gpr 0#5) 0#64).advancePC) := by
    dsimp only [s2, Arm64.Program.evalInst, inst5]
    simp [Arm64.execInstWithSvc, execMoveWide]
  have hs2_run : s2.status = .Running := by
    rw [hs2_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg, Arm64.State.writeReg64, hs1_run]
  have hs2_mem : s2.mem = s.mem.write64 (addr a.out) resVal := by
    rw [hs2_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg, Arm64.State.writeReg64, hs1_mem]
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * (offStr + 2)) := by
    rw [hs2_def, Arm64.State.advancePC, Arm64.State.writeReg, Arm64.State.writeReg64]
    dsimp only; rw [hs1_pc, bitvec_add_assoc_nat, show 4 * (offStr + 1) + 4 = 4 * (offStr + 2) by omega]
  have hs2_sp : s2.sp = e.state.sp := by
    rw [hs2_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg, Arm64.State.writeReg64, hs1_sp]
  have hs2_x0 : s2.readReg64 (argReg 0) = 0#64 := by
    rw [hs2_def]; dsimp only [Arm64.State.advancePC, Arm64.State.writeReg, argReg]
    change (s1.writeReg64 (.gpr 0#5) 0#64).readReg64 (.gpr 0#5) = 0#64
    exact readReg64_writeReg64_eq s1 0#5 0#64 (by decide)
  have hs2_other : ∀ j : BitVec 5, j ≠ 0#5 → s2.readReg64 (.gpr j) = s.readReg64 (.gpr j) := by
    intro j hj
    rw [hs2_def]; dsimp only [Arm64.State.advancePC, Arm64.State.writeReg]
    change (s1.writeReg64 (.gpr 0#5) 0#64).readReg64 (.gpr j) = _
    rw [readReg64_writeReg64_ne _ _ _ _ hj, hs1_keep]
  have hfRet : e.prog.fetchMem s2.mem s2.pc = some inst6 := by
    rw [hs2_pc, codeLoaded_fetchMem (hs2_mem ▸ hs1_mem ▸ hs1_loaded) himg (by omega),
      decode_word_at _ (by omega), hret]
  let f := e.prog.evalInst inst6 s2
  have hf_def : f = s2.setPC (ret e) := by
    dsimp only [f, Arm64.Program.evalInst, inst6]
    simp only [Arm64.execInstWithSvc, hs2_other 30#5 (by decide), hx30]
  have hf_run : f.status = .Running := by rw [hf_def]; simp [Arm64.State.setPC, hs2_run]
  have hf_mem : f.mem = s.mem.write64 (addr a.out) resVal := by
    rw [hf_def]; simp [Arm64.State.setPC, hs2_mem]
  have hf_pc : f.pc = ret e := by rw [hf_def]; rfl
  have hf_sp : f.sp = e.state.sp := by rw [hf_def]; simp [Arm64.State.setPC, hs2_sp]
  have hf_x0 : f.readReg64 (argReg 0) = 0#64 := by
    rw [hf_def]; exact hs2_x0
  have hf_saved : ∀ k, 19 ≤ k → k ≤ 29 → f.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
    intro k hk1 hk2
    rw [hf_def]; dsimp only [Arm64.State.setPC, Arm64.State.readReg64, argReg]
    change s2.readReg64 (.gpr (BitVec.ofNat 5 k)) = _
    rw [hs2_other _ (gpr_nat_ne k 0 (by omega) (by omega) (by omega))]
    exact hsaved k hk1 hk2
  have hf_x18 : f.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) := by
    rw [hf_def]; dsimp only [Arm64.State.setPC, Arm64.State.readReg64, argReg]
    change s2.readReg64 (.gpr 18#5) = _
    rw [hs2_other 18#5 (by decide)]
    exact hx18
  let evs := [e.mkEvent inst4 s, e.mkEvent inst5 s1, e.mkEvent inst6 s2]
  have hwalk : DWalk e.prog e.mkEvent 0 s f evs :=
    dwalk_flat_step hrun hfStr rfl rfl
      (dwalk_flat_step hs1_run hfMov rfl rfl
        (.last hs2_run hfRet rfl hf_run))
  have hev0 : e.mkEvent inst4 s =
      Event.mk s.pc e.state.sp [⟨true, addr a.out, 8⟩] none := by
    rw [hmk]; simp [mkEv, inst4, Lantern.Models.ARM64.dataAccesses, evalAddrMode, hx1,
      Arm64.MemWidth.bytes, callTarget, hsp]
  have hev1 : e.mkEvent inst5 s1 = Event.mk s1.pc e.state.sp [] none := by
    rw [hmk]; simp [mkEv, inst5, Lantern.Models.ARM64.dataAccesses, callTarget, hs1_sp]
  have hev2 : e.mkEvent inst6 s2 = Event.mk s2.pc e.state.sp [] none := by
    rw [hmk]; simp [mkEv, inst6, Lantern.Models.ARM64.dataAccesses, callTarget, hs2_sp]
  refine ⟨f, evs, hwalk, ?_, rfl, ?_, ?_, ?_, ?_, hf_mem, hf_pc, hf_sp, hf_saved, hf_x18, hf_x0⟩
  · simp only [evs,hev0,hev1,hev2,hpc,hs1_pc,hs2_pc]; rfl
  · simp [dataBytes, evs, hev0, hev1, hev2]
  · simp [dataBytes, evs, hev0, hev1, hev2]
  · simp [calls, evs, hev0, hev1, hev2]
  · simp only [stackUse, evs, hev0, hev1, hev2, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, BitVec.sub_self, BitVec.toNat_zero]; rfl

private theorem eval_loop (e : Env) (a : Args) (n : BitVec 64)
    (himg : e.prog.base = e.base ∧
      e.prog.code = words0.toList.flatMap Arm64.Program.wordToBytesLE ∧
      (∀ off, off ∈ List.map (4 * ·) (List.range 20) → e.prog.externAt? (e.base + BitVec.ofNat 64 off) = none))
    (htb : e.textBytes = 80) (hmk : e.mkEvent = mkEv)
    (hn_lt : n.toNat < 2 ^ 64 - 1)
    (hfitOut : Fits a.out 8)
    (hapartOut : ∀ p, Within a.out 8 p → ¬image e p)
    (xNat : Nat) (s : Arm64.State) (x y : BitVec 64)
    (hx_eq : x.toNat = xNat)
    (hrun : s.status = .Running)
    (hlod : e.prog.CodeLoaded s.mem)
    (hmem_eq : s.mem = e.state.mem)
    (hpc : s.pc = e.base + BitVec.ofNat 64 (4 * 10))
    (hsp : s.sp = e.state.sp)
    (hx1 : s.readReg64 (.gpr 1#5) = addr a.out)
    (hx2 : s.readReg64 (.gpr 2#5) = n)
    (hx3 : s.readReg64 (.gpr 3#5) = x)
    (hx4 : s.readReg64 (.gpr 4#5) = y)
    (hsaved : ∀ k, 19 ≤ k → k ≤ 29 → s.readReg64 (argReg k) = e.state.readReg64 (argReg k))
    (hx18 : s.readReg64 (argReg 18) = e.state.readReg64 (argReg 18))
    (hx30 : s.readReg64 (.gpr 30#5) = ret e)
    (hcanW : s.mem.canWrite (addr a.out) 8 = true)
    (hy_lo : n.toNat.sqrt ≤ y.toNat)
    (hy_hi : y.toNat ≤ 2 ^ 63 - 1)
    (hn0_zero : n.toNat = 0 → y.toNat = 0 ∧ x.toNat = 0)
    (hy_pos : y.toNat < x.toNat → 1 ≤ y.toNat) :
    ∃ f evs,
      DWalk e.prog e.mkEvent 0 s f evs ∧
      evs = loopEvents e a (newtonCount n.toNat x.toNat y.toNat) ∧
      evs.length = 5 + 7 * newtonCount n.toNat x.toNat y.toNat ∧
      dataBytes e false evs = [] ∧
      dataBytes e true evs =
        (DataAccess.addresses ⟨true, addr a.out, 8⟩).filter
          (fun p => !decide (stack e p) && !decide (image e p)) ∧
      calls e evs = [] ∧
      stackUse e evs = 0 ∧
      f.mem = e.state.mem.write64 (addr a.out) (BitVec.ofNat 64 (newtonRun n.toNat x.toNat y.toNat)) ∧
      f.pc = ret e ∧
      f.sp = e.state.sp ∧
      (∀ k, 19 ≤ k → k ≤ 29 → f.readReg64 (argReg k) = e.state.readReg64 (argReg k)) ∧
      f.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) ∧
      f.readReg64 (argReg 0) = 0#64 := by
  subst hx_eq
  have hf10 : e.prog.fetchMem s.mem s.pc = some inst10 := by
    rw [hpc, codeLoaded_fetchMem hlod himg (by omega), decode_word_at 10 (by omega)]; rfl
  obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = e.prog.evalInst inst10 s := ⟨_, rfl⟩
  have hs1_def : s1 = ((s.setPState (AddWithCarry64 y (~~~x) true).2).advancePC) := by
    rw [hs1_eq]; dsimp only [Arm64.Program.evalInst, inst10]
    simp [Arm64.execInstWithSvc, execAddSubShift, evalAddSub, Arm64.State.readReg,
      shiftVal_w64_lsl_0, hx3, hx4, writeReg_xzr]
  have hs1_run : s1.status = .Running := by
    rw [hs1_def]; simp [Arm64.State.advancePC, Arm64.State.setPState, hrun]
  have hs1_mem : s1.mem = s.mem := by
    rw [hs1_def]; simp [Arm64.State.advancePC, Arm64.State.setPState]
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * 11) := by
    rw [hs1_def, Arm64.State.advancePC, Arm64.State.setPState]
    dsimp only; rw [hpc, bitvec_add_assoc_nat]
  have hs1_sp : s1.sp = e.state.sp := by
    rw [hs1_def]; simp [Arm64.State.advancePC, Arm64.State.setPState, hsp]
  have hs1_reg : ∀ r, s1.readReg64 r = s.readReg64 r := fun r => by
    rw [hs1_def]; simp [Arm64.State.advancePC, Arm64.State.setPState, Arm64.State.readReg64]
  have hs1_cond : ConditionHolds .CS s1.pstate = decide (x.toNat ≤ y.toNat) := by
    rw [hs1_def]; simp [Arm64.State.advancePC, Arm64.State.setPState, ConditionHolds, cmp_cs_flag]
  have hs1_loaded : e.prog.CodeLoaded s1.mem := hs1_mem ▸ hlod
  have hf11 : e.prog.fetchMem s1.mem s1.pc = some inst11 := by
    rw [hs1_pc, codeLoaded_fetchMem hs1_loaded himg (by omega), decode_word_at 11 (by omega)]; rfl
  by_cases hlt : y.toNat < x.toNat
  · have hcs_f : ConditionHolds .CS s1.pstate = false := by
      rw [hs1_cond]; exact decide_eq_false (by omega)
    obtain ⟨s2, hs2_eq⟩ : ∃ s2, s2 = e.prog.evalInst inst11 s1 := ⟨_, rfl⟩
    have hs2_def : s2 = s1.advancePC := by
      rw [hs2_eq]; dsimp only [Arm64.Program.evalInst, inst11]
      simp [Arm64.execInstWithSvc, hcs_f]
    have hs2_run : s2.status = .Running := by
      rw [hs2_def]; simp [Arm64.State.advancePC, hs1_run]
    have hs2_mem : s2.mem = s.mem := by rw [hs2_def]; simp [Arm64.State.advancePC, hs1_mem]
    have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * 12) := by
      rw [hs2_def, Arm64.State.advancePC]; dsimp only; rw [hs1_pc, bitvec_add_assoc_nat]
    have hs2_sp : s2.sp = e.state.sp := by rw [hs2_def]; simp [Arm64.State.advancePC, hs1_sp]
    have hs2_reg : ∀ r, s2.readReg64 r = s.readReg64 r := fun r => by
      rw [hs2_def]; simp only [Arm64.State.advancePC]; exact hs1_reg r
    have hs2_loaded : e.prog.CodeLoaded s2.mem := hs2_mem ▸ hlod
    have hf12 : e.prog.fetchMem s2.mem s2.pc = some inst12 := by
      rw [hs2_pc, codeLoaded_fetchMem hs2_loaded himg (by omega), decode_word_at 12 (by omega)]; rfl
    obtain ⟨s3, hs3_eq⟩ : ∃ s3, s3 = e.prog.evalInst inst12 s2 := ⟨_, rfl⟩
    have hs3_def : s3 = ((s2.writeReg .W64 (.gpr 3#5) y).advancePC) := by
      rw [hs3_eq]; dsimp only [Arm64.Program.evalInst, inst12]
      have hxzr : s2.readReg64 .xzr = 0#64 := rfl
      simp [Arm64.execInstWithSvc, execLogicalShift, evalLogical, Arm64.State.readReg, hxzr,
        shiftVal_w64_lsl_0, hs2_reg, hx4, BitVec.zero_or]
    have hs3_run : s3.status = .Running := by
      rw [hs3_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg, Arm64.State.writeReg64, hs2_run]
    have hs3_mem : s3.mem = s.mem := by
      rw [hs3_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg, Arm64.State.writeReg64, hs2_mem]
    have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (4 * 13) := by
      rw [hs3_def, Arm64.State.advancePC, Arm64.State.writeReg, Arm64.State.writeReg64]
      dsimp only; rw [hs2_pc, bitvec_add_assoc_nat]
    have hs3_sp : s3.sp = e.state.sp := by
      rw [hs3_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg, Arm64.State.writeReg64, hs2_sp]
    have hs3_x3 : s3.readReg64 (.gpr 3#5) = y := by
      rw [hs3_def]; dsimp only [Arm64.State.advancePC, Arm64.State.writeReg]
      change (s2.writeReg64 (.gpr 3#5) y).readReg64 (.gpr 3#5) = y
      exact readReg64_writeReg64_eq s2 3#5 y (by decide)
    have hs3_ne : ∀ j : BitVec 5, j ≠ 3#5 → s3.readReg64 (.gpr j) = s.readReg64 (.gpr j) := by
      intro j hj
      rw [hs3_def]; dsimp only [Arm64.State.advancePC, Arm64.State.writeReg]
      change (s2.writeReg64 (.gpr 3#5) y).readReg64 (.gpr j) = _
      rw [readReg64_writeReg64_ne s2 3#5 j _ hj, hs2_reg]
    have hs3_loaded : e.prog.CodeLoaded s3.mem := hs3_mem ▸ hlod
    have hf13 : e.prog.fetchMem s3.mem s3.pc = some inst13 := by
      rw [hs3_pc, codeLoaded_fetchMem hs3_loaded himg (by omega), decode_word_at 13 (by omega)]; rfl
    have hy1 : 1 ≤ y.toNat := hy_pos hlt
    have hy_nz : (y == 0#64) = false := beq_false_of_ne (fun h => by
      have := congrArg BitVec.toNat h; simp at this; omega)
    let q : BitVec 64 := n / y
    obtain ⟨s4, hs4_eq⟩ : ∃ s4, s4 = e.prog.evalInst inst13 s3 := ⟨_, rfl⟩
    have hs4_def : s4 = ((s3.writeReg .W64 (.gpr 5#5) q).advancePC) := by
      rw [hs4_eq]; dsimp only [Arm64.Program.evalInst, inst13, q]
      simp [Arm64.execInstWithSvc, execDataProc2, Arm64.State.readReg, hs3_ne 2#5 (by decide),
        hx2, hs3_x3, hy_nz]
    have hs4_run : s4.status = .Running := by
      rw [hs4_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg, Arm64.State.writeReg64, hs3_run]
    have hs4_mem : s4.mem = s.mem := by
      rw [hs4_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg, Arm64.State.writeReg64, hs3_mem]
    have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (4 * 14) := by
      rw [hs4_def, Arm64.State.advancePC, Arm64.State.writeReg, Arm64.State.writeReg64]
      dsimp only; rw [hs3_pc, bitvec_add_assoc_nat]
    have hs4_sp : s4.sp = e.state.sp := by
      rw [hs4_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg, Arm64.State.writeReg64, hs3_sp]
    have hs4_x5 : s4.readReg64 (.gpr 5#5) = q := by
      rw [hs4_def]; dsimp only [Arm64.State.advancePC, Arm64.State.writeReg]
      change (s3.writeReg64 (.gpr 5#5) q).readReg64 (.gpr 5#5) = q
      exact readReg64_writeReg64_eq s3 5#5 q (by decide)
    have hs4_ne : ∀ j : BitVec 5, j ≠ 5#5 → s4.readReg64 (.gpr j) = s3.readReg64 (.gpr j) := by
      intro j hj
      rw [hs4_def]; dsimp only [Arm64.State.advancePC, Arm64.State.writeReg]
      change (s3.writeReg64 (.gpr 5#5) q).readReg64 (.gpr j) = _
      exact readReg64_writeReg64_ne s3 5#5 j _ hj
    have hs4_loaded : e.prog.CodeLoaded s4.mem := hs4_mem ▸ hlod
    have hf14 : e.prog.fetchMem s4.mem s4.pc = some inst14 := by
      rw [hs4_pc, codeLoaded_fetchMem hs4_loaded himg (by omega), decode_word_at 14 (by omega)]; rfl
    obtain ⟨s5, hs5_eq⟩ : ∃ s5, s5 = e.prog.evalInst inst14 s4 := ⟨_, rfl⟩
    have hs5_def : s5 = ((s4.writeReg .W64 (.gpr 5#5) (y + q)).advancePC) := by
      rw [hs5_eq]; dsimp only [Arm64.Program.evalInst, inst14]
      simp [Arm64.execInstWithSvc, execAddSubShift, evalAddSub, Arm64.State.readReg,
        shiftVal_w64_lsl_0, hs4_ne 3#5 (by decide), hs3_x3, hs4_x5,
        addWithCarry64_false_res]
    have hs5_run : s5.status = .Running := by
      rw [hs5_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg, Arm64.State.writeReg64, hs4_run]
    have hs5_mem : s5.mem = s.mem := by
      rw [hs5_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg, Arm64.State.writeReg64, hs4_mem]
    have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (4 * 15) := by
      rw [hs5_def, Arm64.State.advancePC, Arm64.State.writeReg, Arm64.State.writeReg64]
      dsimp only; rw [hs4_pc, bitvec_add_assoc_nat]
    have hs5_sp : s5.sp = e.state.sp := by
      rw [hs5_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg, Arm64.State.writeReg64, hs4_sp]
    have hs5_x5 : s5.readReg64 (.gpr 5#5) = y + q := by
      rw [hs5_def]; dsimp only [Arm64.State.advancePC, Arm64.State.writeReg]
      change (s4.writeReg64 (.gpr 5#5) (y + q)).readReg64 (.gpr 5#5) = y + q
      exact readReg64_writeReg64_eq s4 5#5 (y + q) (by decide)
    have hs5_ne : ∀ j : BitVec 5, j ≠ 5#5 → s5.readReg64 (.gpr j) = s3.readReg64 (.gpr j) := by
      intro j hj
      rw [hs5_def]; dsimp only [Arm64.State.advancePC, Arm64.State.writeReg]
      change (s4.writeReg64 (.gpr 5#5) (y + q)).readReg64 (.gpr j) = _
      rw [readReg64_writeReg64_ne s4 5#5 j _ hj, hs4_ne j hj]
    have hs5_loaded : e.prog.CodeLoaded s5.mem := hs5_mem ▸ hlod
    have hf15 : e.prog.fetchMem s5.mem s5.pc = some inst15 := by
      rw [hs5_pc, codeLoaded_fetchMem hs5_loaded himg (by omega), decode_word_at 15 (by omega)]; rfl
    obtain ⟨s6, hs6_eq⟩ : ∃ s6, s6 = e.prog.evalInst inst15 s5 := ⟨_, rfl⟩
    have hs6_def : s6 = ((s5.writeReg .W64 (.gpr 4#5) ((y + q) >>> 1)).advancePC) := by
      rw [hs6_eq]; dsimp only [Arm64.Program.evalInst, inst15]
      simp [Arm64.execInstWithSvc, execBitfield, evalBitfield_ubfm_1_63, Arm64.State.readReg,
        hs5_x5]
    have hs6_run : s6.status = .Running := by
      rw [hs6_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg, Arm64.State.writeReg64, hs5_run]
    have hs6_mem : s6.mem = s.mem := by
      rw [hs6_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg, Arm64.State.writeReg64, hs5_mem]
    have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (4 * 16) := by
      rw [hs6_def, Arm64.State.advancePC, Arm64.State.writeReg, Arm64.State.writeReg64]
      dsimp only; rw [hs5_pc, bitvec_add_assoc_nat]
    have hs6_sp : s6.sp = e.state.sp := by
      rw [hs6_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg, Arm64.State.writeReg64, hs5_sp]
    have hs6_x4 : s6.readReg64 (.gpr 4#5) = (y + q) >>> 1 := by
      rw [hs6_def]; dsimp only [Arm64.State.advancePC, Arm64.State.writeReg]
      change (s5.writeReg64 (.gpr 4#5) ((y + q) >>> 1)).readReg64 (.gpr 4#5) = _
      exact readReg64_writeReg64_eq s5 4#5 ((y + q) >>> 1) (by decide)
    have hs6_ne : ∀ j : BitVec 5, j ≠ 4#5 → j ≠ 5#5 → s6.readReg64 (.gpr j) = s3.readReg64 (.gpr j) := by
      intro j hj4 hj5
      rw [hs6_def]; dsimp only [Arm64.State.advancePC, Arm64.State.writeReg]
      change (s5.writeReg64 (.gpr 4#5) ((y + q) >>> 1)).readReg64 (.gpr j) = _
      rw [readReg64_writeReg64_ne s5 4#5 j _ hj4, hs5_ne j hj5]
    have hs6_loaded : e.prog.CodeLoaded s6.mem := hs6_mem ▸ hlod
    have hf16 : e.prog.fetchMem s6.mem s6.pc = some inst16 := by
      rw [hs6_pc, codeLoaded_fetchMem hs6_loaded himg (by omega), decode_word_at 16 (by omega)]; rfl
    obtain ⟨s7, hs7_eq⟩ : ∃ s7, s7 = e.prog.evalInst inst16 s6 := ⟨_, rfl⟩
    have hs7_def : s7 = s6.setPC (e.base + BitVec.ofNat 64 (4 * 10)) := by
      rw [hs7_eq]; dsimp only [Arm64.Program.evalInst, inst16]
      simp only [Arm64.execInstWithSvc, hs6_pc]
      rw [BitVec.add_assoc]; exact congrArg s6.setPC (congrArg (e.base + ·) (by decide))
    have hs7_run : s7.status = .Running := by rw [hs7_def]; simp [Arm64.State.setPC, hs6_run]
    have hs7_mem : s7.mem = s.mem := by rw [hs7_def]; simp [Arm64.State.setPC, hs6_mem]
    have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 (4 * 10) := by rw [hs7_def]; rfl
    have hs7_sp : s7.sp = e.state.sp := by rw [hs7_def]; simp [Arm64.State.setPC, hs6_sp]
    have hs7_reg : ∀ r, s7.readReg64 r = s6.readReg64 r := fun r => by
      rw [hs7_def]; simp [Arm64.State.setPC, Arm64.State.readReg64]
    have hs7_loaded : e.prog.CodeLoaded s7.mem := hs7_mem ▸ hlod
    have hs7_mem_eq : s7.mem = e.state.mem := hs7_mem.trans hmem_eq
    have hs7_x1 : s7.readReg64 (.gpr 1#5) = addr a.out := by
      rw [hs7_reg, hs6_ne 1#5 (by decide) (by decide), hs3_ne 1#5 (by decide), hx1]
    have hs7_x2 : s7.readReg64 (.gpr 2#5) = n := by
      rw [hs7_reg, hs6_ne 2#5 (by decide) (by decide), hs3_ne 2#5 (by decide), hx2]
    have hs7_x3 : s7.readReg64 (.gpr 3#5) = y := by
      rw [hs7_reg, hs6_ne 3#5 (by decide) (by decide), hs3_x3]
    have hs7_saved : ∀ k, 19 ≤ k → k ≤ 29 → s7.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
      intro k hk1 hk2
      rw [hs7_reg]; dsimp only [argReg]
      rw [hs6_ne _ (gpr_nat_ne k 4 (by omega) (by omega) (by omega))
        (gpr_nat_ne k 5 (by omega) (by omega) (by omega)),
        hs3_ne _ (gpr_nat_ne k 3 (by omega) (by omega) (by omega))]
      exact hsaved k hk1 hk2
    have hs7_x18 : s7.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) := by
      rw [hs7_reg]; dsimp only [argReg]
      rw [hs6_ne 18#5 (by decide) (by decide), hs3_ne 18#5 (by decide)]; exact hx18
    have hs7_x30 : s7.readReg64 (.gpr 30#5) = ret e := by
      rw [hs7_reg, hs6_ne 30#5 (by decide) (by decide), hs3_ne 30#5 (by decide), hx30]
    have hcanW7 : s7.mem.canWrite (addr a.out) 8 = true := hs7_mem ▸ hcanW
    have hq_nat : q.toNat = n.toNat / y.toNat := by
      simp only [q, BitVec.toNat_udiv]
    have hadd_lt : y.toNat + n.toNat / y.toNat < 2 ^ 64 :=
      newtonStep_add_lt n.toNat y.toNat hn_lt hy_lo hy_hi hy1
    let y' : BitVec 64 := BitVec.ofNat 64 (newtonStep n.toNat y.toNat)
    have hy'_eq : (y + q) >>> 1 = y' := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_add, hq_nat,
        Nat.mod_eq_of_lt hadd_lt]
      simp only [y', BitVec.toNat_ofNat, newtonStep, Nat.pow_one]
      rw [Nat.mod_eq_of_lt (by omega)]
    have hs7_x4 : s7.readReg64 (.gpr 4#5) = y' := by
      rw [hs7_reg, hs6_x4, hy'_eq]
    have hy'_nat : y'.toNat = newtonStep n.toNat y.toNat := by
      simp only [y', BitVec.toNat_ofNat]; unfold newtonStep; exact Nat.mod_eq_of_lt (by omega)
    have hy'_lo : n.toNat.sqrt ≤ y'.toNat := by
      rw [hy'_nat]; exact newtonStep_ge_sqrt n.toNat y.toNat hy1
    have hy'_hi : y'.toNat ≤ 2 ^ 63 - 1 := by
      rw [hy'_nat]; unfold newtonStep; omega
    have hy'_pos : y'.toNat < y.toNat → 1 ≤ y'.toNat := by
      intro _
      have hn_nz : n.toNat ≠ 0 := fun h => by have := hn0_zero h; omega
      exact Nat.le_trans (sqrt_pos_of_pos (Nat.pos_of_ne_zero hn_nz)) hy'_lo
    obtain ⟨f, evs_rest, hwalk_rest, events_rest, hlen_rest, hdr_rest, hdw_rest, hcalls_rest, hstk_rest,
      hmem_rest, hpc_rest, hsp_rest, hsaved_rest, hx18_rest, hx0_rest⟩ :=
      eval_loop e a n himg htb hmk hn_lt hfitOut hapartOut y.toNat s7 y y' rfl
        hs7_run hs7_loaded hs7_mem_eq hs7_pc hs7_sp hs7_x1 hs7_x2 hs7_x3 hs7_x4
        hs7_saved hs7_x18 hs7_x30 hcanW7 hy'_lo hy'_hi (fun h => by have := hn0_zero h; omega) hy'_pos
    let evs7 := [e.mkEvent inst10 s, e.mkEvent inst11 s1, e.mkEvent inst12 s2,
      e.mkEvent inst13 s3, e.mkEvent inst14 s4, e.mkEvent inst15 s5, e.mkEvent inst16 s6]
    have hwalk : DWalk e.prog e.mkEvent 0 s f (evs7 ++ evs_rest) :=
      dwalk_flat_step hrun hf10 rfl rfl
        (hs1_eq ▸ dwalk_flat_step hs1_run hf11 rfl rfl
          (hs2_eq ▸ dwalk_flat_step hs2_run hf12 rfl rfl
            (hs3_eq ▸ dwalk_flat_step hs3_run hf13 rfl rfl
              (hs4_eq ▸ dwalk_flat_step hs4_run hf14 rfl rfl
                (hs5_eq ▸ dwalk_flat_step hs5_run hf15 rfl rfl
                  (hs6_eq ▸ dwalk_flat_step hs6_run hf16 rfl rfl (hs7_eq ▸ hwalk_rest)))))))
    have hev10 : e.mkEvent inst10 s = Event.mk s.pc e.state.sp [] none := by
      rw [hmk]; simp [mkEv, inst10, Lantern.Models.ARM64.dataAccesses, callTarget, hsp]
    have hev11 : e.mkEvent inst11 s1 = Event.mk s1.pc e.state.sp [] none := by
      rw [hmk]; simp [mkEv, inst11, Lantern.Models.ARM64.dataAccesses, callTarget, hs1_sp]
    have hev12 : e.mkEvent inst12 s2 = Event.mk s2.pc e.state.sp [] none := by
      rw [hmk]; simp [mkEv, inst12, Lantern.Models.ARM64.dataAccesses, callTarget, hs2_sp]
    have hev13 : e.mkEvent inst13 s3 = Event.mk s3.pc e.state.sp [] none := by
      rw [hmk]; simp [mkEv, inst13, Lantern.Models.ARM64.dataAccesses, callTarget, hs3_sp]
    have hev14 : e.mkEvent inst14 s4 = Event.mk s4.pc e.state.sp [] none := by
      rw [hmk]; simp [mkEv, inst14, Lantern.Models.ARM64.dataAccesses, callTarget, hs4_sp]
    have hev15 : e.mkEvent inst15 s5 = Event.mk s5.pc e.state.sp [] none := by
      rw [hmk]; simp [mkEv, inst15, Lantern.Models.ARM64.dataAccesses, callTarget, hs5_sp]
    have hev16 : e.mkEvent inst16 s6 = Event.mk s6.pc e.state.sp [] none := by
      rw [hmk]; simp [mkEv, inst16, Lantern.Models.ARM64.dataAccesses, callTarget, hs6_sp]
    have hcount_eq : newtonCount n.toNat x.toNat y.toNat = 1 + newtonCount n.toNat y.toNat y'.toNat := by
      conv => lhs; unfold newtonCount
      simp only [hlt, ↓reduceDIte, hy'_nat]
    have hrun_eq : newtonRun n.toNat x.toNat y.toNat = newtonRun n.toNat y.toNat y'.toNat := by
      conv => lhs; unfold newtonRun
      simp only [hlt, ↓reduceDIte, hy'_nat]
    refine ⟨f, evs7 ++ evs_rest, hwalk, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hpc_rest, hsp_rest, hsaved_rest, hx18_rest, hx0_rest⟩
    · simp only [events_rest,evs7,hev10,hev11,hev12,hev13,hev14,hev15,hev16,hpc,hs1_pc,hs2_pc,hs3_pc,hs4_pc,hs5_pc,hs6_pc,hcount_eq,Nat.add_comm 1,loopEvents] <;> rfl
    · simp only [List.length_append, hlen_rest, hcount_eq]; change 7 + (5 + 7 * _) = _; omega
    · simp only [dataBytes, evs7, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        hev10, hev11, hev12, hev13, hev14, hev15, hev16, List.append_nil, List.filter_append]
      exact hdr_rest
    · simp only [dataBytes, evs7, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        hev10, hev11, hev12, hev13, hev14, hev15, hev16, List.append_nil, List.filter_append]
      exact hdw_rest
    · simp only [calls, evs7, List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
        hev10, hev11, hev12, hev13, hev14, hev15, hev16]
      exact hcalls_rest
    · simp only [stackUse, evs7, List.map_append, List.map_cons, List.map_nil, List.foldl_append,
        List.foldl_cons, List.foldl_nil, hev10, hev11, hev12, hev13, hev14, hev15, hev16,
        BitVec.sub_self, BitVec.toNat_zero, Nat.max_self]
      exact hstk_rest
    · rw [hmem_rest, hrun_eq]
  · have hge : x.toNat ≤ y.toNat := by omega
    have hcs_t : ConditionHolds .CS s1.pstate = true := by
      rw [hs1_cond]; exact decide_eq_true hge
    obtain ⟨s2, hs2_eq⟩ : ∃ s2, s2 = e.prog.evalInst inst11 s1 := ⟨_, rfl⟩
    have hs2_def : s2 = s1.setPC (e.base + BitVec.ofNat 64 (4 * 17)) := by
      rw [hs2_eq]; dsimp only [Arm64.Program.evalInst, inst11]
      simp only [Arm64.execInstWithSvc, hcs_t, ↓reduceIte, hs1_pc]
      rw [BitVec.add_assoc]; exact congrArg s1.setPC (congrArg (e.base + ·) (by decide))
    have hs2_run : s2.status = .Running := by rw [hs2_def]; simp [Arm64.State.setPC, hs1_run]
    have hs2_mem : s2.mem = s.mem := by rw [hs2_def]; simp [Arm64.State.setPC, hs1_mem]
    have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * 17) := by rw [hs2_def]; rfl
    have hs2_sp : s2.sp = e.state.sp := by rw [hs2_def]; simp [Arm64.State.setPC, hs1_sp]
    have hs2_reg : ∀ r, s2.readReg64 r = s.readReg64 r := fun r => by
      rw [hs2_def]; simp only [Arm64.State.setPC, Arm64.State.readReg64]; exact hs1_reg r
    have hs2_loaded : e.prog.CodeLoaded s2.mem := hs2_mem ▸ hlod
    have hs2_saved : ∀ k, 19 ≤ k → k ≤ 29 → s2.readReg64 (argReg k) = e.state.readReg64 (argReg k) := fun k hk1 hk2 => by
      rw [hs2_reg]; exact hsaved k hk1 hk2
    obtain ⟨f, evs_ep, hwalk_ep, events_ep, hlen_ep, hdr_ep, hdw_ep, hcalls_ep, hstk_ep,
      hmem_ep, hpc_ep, hsp_ep, hsaved_ep, hx18_ep, hx0_ep⟩ :=
      eval_str_ret e s2 a x 17 (by omega) himg htb hmk rfl rfl rfl
        hs2_run hs2_loaded hs2_pc hs2_sp (by rw [hs2_reg, hx1]) (by rw [hs2_reg, hx3])
        hs2_saved (by rw [hs2_reg, hx18]) (by rw [hs2_reg, hx30]) (hs2_mem ▸ hcanW) hfitOut hapartOut
    let evs2 := [e.mkEvent inst10 s, e.mkEvent inst11 s1]
    have hwalk : DWalk e.prog e.mkEvent 0 s f (evs2 ++ evs_ep) :=
      dwalk_flat_step hrun hf10 rfl rfl (hs1_eq ▸ dwalk_flat_step hs1_run hf11 rfl rfl (hs2_eq ▸ hwalk_ep))
    have hev10 : e.mkEvent inst10 s = Event.mk s.pc e.state.sp [] none := by
      rw [hmk]; simp [mkEv, inst10, Lantern.Models.ARM64.dataAccesses, callTarget, hsp]
    have hev11 : e.mkEvent inst11 s1 = Event.mk s1.pc e.state.sp [] none := by
      rw [hmk]; simp [mkEv, inst11, Lantern.Models.ARM64.dataAccesses, callTarget, hs1_sp]
    have hcount0 : newtonCount n.toNat x.toNat y.toNat = 0 := by
      unfold newtonCount; rw [dite_eq_right (fun h => absurd h hlt)]
    have hrun0 : newtonRun n.toNat x.toNat y.toNat = x.toNat := by
      unfold newtonRun; rw [dite_eq_right (fun h => absurd h hlt)]
    have hbv_x : BitVec.ofNat 64 (newtonRun n.toNat x.toNat y.toNat) = x := by
      rw [hrun0]; simp
    refine ⟨f, evs2 ++ evs_ep, hwalk, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hpc_ep, hsp_ep, hsaved_ep, hx18_ep, hx0_ep⟩
    · simp only [events_ep,evs2,hev10,hev11,hpc,hs1_pc,hcount0,loopEvents] <;> rfl
    · simp only [List.length_append, hlen_ep, hcount0]; rfl
    · simp only [dataBytes, evs2, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        hev10, hev11, List.append_nil, List.filter_append]
      exact hdr_ep
    · simp only [dataBytes, evs2, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        hev10, hev11, List.append_nil, List.filter_append]
      exact hdw_ep
    · simp only [calls, evs2, List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
        hev10, hev11]
      exact hcalls_ep
    · simp only [stackUse, evs2, List.map_append, List.map_cons, List.map_nil, List.foldl_append,
        List.foldl_cons, List.foldl_nil, hev10, hev11, BitVec.sub_self, BitVec.toNat_zero, Nat.max_self]
      exact hstk_ep
    · rw [hmem_ep, hs2_mem, hmem_eq, hbv_x]
termination_by xNat
decreasing_by exact Nat.lt_of_lt_of_eq hlt hx_eq

/-! ## Top-level execution proof -/

theorem exec_run {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ent : spec.entry m a) (adm : machine.admissible e m a) :
    ∃ f evs,
      DWalk e.prog e.mkEvent 0 e.state f evs ∧
      evs = rootEvents e a (u64At m a.n) ∧
      evs.length ≤ 459 ∧
      evs.length = (if u64At m a.n = 2 ^ 64 - 1 then 7 else 11 + 7 * newtonCount (u64At m a.n) (u64At m a.n) ((u64At m a.n + 1) / 2)) ∧
      dataBytes e false evs =
        (DataAccess.addresses ⟨false, addr a.n, 8⟩).filter
          (fun p => !decide (stack e p) && !decide (image e p)) ∧
      dataBytes e true evs =
        (DataAccess.addresses ⟨true, addr a.out, 8⟩).filter
          (fun p => !decide (stack e p) && !decide (image e p)) ∧
      calls e evs = [] ∧
      stackUse e evs = 0 ∧
      f.mem = e.state.mem.write64 (addr a.out) (BitVec.ofNat 64 (ref (u64At m a.n))) ∧
      f.pc = ret e ∧
      f.sp = e.state.sp ∧
      (∀ k, 19 ≤ k → k ≤ 29 → f.readReg64 (argReg k) = e.state.readReg64 (argReg k)) ∧
      f.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) ∧
      f.readReg64 (argReg 0) = 0#64 := by
  obtain ⟨⟨v, _, htb, heo, hpb, hpc_code, hext, hmk⟩, hadm⟩ := adm
  have himg : e.prog.base = e.base ∧
      e.prog.code = words0.toList.flatMap Arm64.Program.wordToBytesLE ∧
      (∀ off, off ∈ List.map (4 * ·) (List.range 20) → e.prog.externAt? (e.base + BitVec.ofNat 64 off) = none) :=
    ⟨hpb, hpc_code, hext⟩
  have hfitN : Fits a.n 8 := ent.2.2.1
  have hfitOut : Fits a.out 8 := ent.2.2.2.1
  have hx0 : e.state.readReg64 (.gpr 0#5) = addr a.n := by
    simpa [argReg, argList, addr] using hadm.argRegs 0 (by simp [argList])
  have hx1 : e.state.readReg64 (.gpr 1#5) = addr a.out := by
    simpa [argReg, argList, addr] using hadm.argRegs 1 (by simp [argList])
  have hpc0 : e.state.pc = e.base + BitVec.ofNat 64 (4 * 0) := by rw [hadm.pc, heo]
  have hf0 : e.prog.fetchMem e.state.mem e.state.pc = some inst0 := by
    rw [hpc0, codeLoaded_fetchMem hadm.loaded himg (by omega), decode_word_at 0 (by omega)]; rfl
  have hcanR : e.state.mem.canRead (addr a.n) 8 = true := by
    apply canRead_8_of_bytes
    intro k hk
    apply hadm.readPerm
    show Within a.n 8 (addr a.n + BitVec.ofNat 64 k)
    unfold Within addr
    have ha : a.n + 8 ≤ 2 ^ 64 := hfitN
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : a.n < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : a.n + k < 2 ^ 64)]
    omega
  have hcanW : e.state.mem.canWrite (addr a.out) 8 = true := by
    apply canWrite_8_of_bytes
    intro k hk
    refine (hadm.writePerm _ ?_).2
    show Within a.out 8 (addr a.out + BitVec.ofNat 64 k)
    unfold Within addr
    have ha : a.out + 8 ≤ 2 ^ 64 := hfitOut
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : a.out < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : a.out + k < 2 ^ 64)]
    omega
  let nVal : BitVec 64 := e.state.mem.read64 (addr a.n)
  have hnVal_nat : nVal.toNat = u64At m a.n := by
    rw [readLE_read64 e.state.mem a.n hfitN]
    have hmem : (fun p => e.state.mem.read8 p) = m := funext hadm.memory
    rw [hmem]
  obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = e.prog.evalInst inst0 e.state := ⟨_, rfl⟩
  have hs1_def : s1 = ((e.state.writeReg .W64 (.gpr 2#5) nVal).advancePC) := by
    rw [hs1_eq]; dsimp only [Arm64.Program.evalInst, inst0, nVal]
    simp [Arm64.execInstWithSvc, execLdr, checkAddrSPAligned, checkRegSPAligned, Arm64.AddrMode.baseReg,
      evalAddrMode, hx0, hcanR, Arm64.Memory.readSized]
  have hs1_run : s1.status = .Running := by
    rw [hs1_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg, Arm64.State.writeReg64, hadm.running]
  have hs1_mem : s1.mem = e.state.mem := by
    rw [hs1_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg, Arm64.State.writeReg64]
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * 1) := by
    rw [hs1_def, Arm64.State.advancePC, Arm64.State.writeReg, Arm64.State.writeReg64]
    dsimp only; rw [hpc0, bitvec_add_assoc_nat]
  have hs1_sp : s1.sp = e.state.sp := by
    rw [hs1_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg, Arm64.State.writeReg64]
  have hs1_x2 : s1.readReg64 (.gpr 2#5) = nVal := by
    rw [hs1_def]; dsimp only [Arm64.State.advancePC, Arm64.State.writeReg]
    exact readReg64_writeReg64_eq _ 2#5 nVal (by decide)
  have hs1_ne : ∀ j : BitVec 5, j ≠ 2#5 → s1.readReg64 (.gpr j) = e.state.readReg64 (.gpr j) := by
    intro j hj
    rw [hs1_def]; dsimp only [Arm64.State.advancePC, Arm64.State.writeReg]
    exact readReg64_writeReg64_ne _ _ _ _ hj
  have hs1_loaded : e.prog.CodeLoaded s1.mem := hs1_mem ▸ hadm.loaded
  have hf1 : e.prog.fetchMem s1.mem s1.pc = some inst1 := by
    rw [hs1_pc, codeLoaded_fetchMem hs1_loaded himg (by omega), decode_word_at 1 (by omega)]; rfl
  obtain ⟨s2, hs2_eq⟩ : ∃ s2, s2 = e.prog.evalInst inst1 s1 := ⟨_, rfl⟩
  have hs2_def : s2 = ((s1.setPState (AddWithCarry64 nVal 1#64 false).2).advancePC) := by
    rw [hs2_eq]; dsimp only [Arm64.Program.evalInst, inst1]
    simp [Arm64.execInstWithSvc, execAddSubImm, evalAddSub, Arm64.State.readReg,
      hs1_x2, writeReg_xzr]
  have hs2_run : s2.status = .Running := by
    rw [hs2_def]; simp [Arm64.State.advancePC, Arm64.State.setPState, hs1_run]
  have hs2_mem : s2.mem = e.state.mem := by
    rw [hs2_def]; simp [Arm64.State.advancePC, Arm64.State.setPState, hs1_mem]
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * 2) := by
    rw [hs2_def, Arm64.State.advancePC, Arm64.State.setPState]
    dsimp only; rw [hs1_pc, bitvec_add_assoc_nat]
  have hs2_sp : s2.sp = e.state.sp := by
    rw [hs2_def]; simp [Arm64.State.advancePC, Arm64.State.setPState, hs1_sp]
  have hs2_reg : ∀ r, s2.readReg64 r = s1.readReg64 r := fun r => by
    rw [hs2_def]; simp [Arm64.State.advancePC, Arm64.State.setPState, Arm64.State.readReg64]
  have hs2_cond : ConditionHolds .NE s2.pstate = decide (nVal ≠ 0xffffffffffffffff#64) := by
    rw [hs2_def]; simp [Arm64.State.advancePC, Arm64.State.setPState, cmn_ne_flag]
  have hs2_loaded : e.prog.CodeLoaded s2.mem := hs2_mem ▸ hadm.loaded
  have hf2 : e.prog.fetchMem s2.mem s2.pc = some inst2 := by
    rw [hs2_pc, codeLoaded_fetchMem hs2_loaded himg (by omega), decode_word_at 2 (by omega)]; rfl
  have hev0 : e.mkEvent inst0 e.state =
      Event.mk e.state.pc e.state.sp [⟨false, addr a.n, 8⟩] none := by
    rw [hmk]; simp [mkEv, inst0, Lantern.Models.ARM64.dataAccesses, evalAddrMode, hx0,
      Arm64.MemWidth.bytes, callTarget]
  have hev1 : e.mkEvent inst1 s1 = Event.mk s1.pc e.state.sp [] none := by
    rw [hmk]; simp [mkEv, inst1, Lantern.Models.ARM64.dataAccesses, callTarget, hs1_sp]
  have hev2 : e.mkEvent inst2 s2 = Event.mk s2.pc e.state.sp [] none := by
    rw [hmk]; simp [mkEv, inst2, Lantern.Models.ARM64.dataAccesses, callTarget, hs2_sp]
  by_cases hmax : u64At m a.n = 2 ^ 64 - 1
  · have hmax_bv : nVal = 0xffffffffffffffff#64 := by
      apply BitVec.eq_of_toNat_eq; rw [hnVal_nat, hmax]; rfl
    have hne_f : ConditionHolds .NE s2.pstate = false := by
      rw [hs2_cond, hmax_bv]; decide
    obtain ⟨s3, hs3_eq⟩ : ∃ s3, s3 = e.prog.evalInst inst2 s2 := ⟨_, rfl⟩
    have hs3_def : s3 = s2.advancePC := by
      rw [hs3_eq]; dsimp only [Arm64.Program.evalInst, inst2]
      simp [Arm64.execInstWithSvc, hne_f]
    have hs3_run : s3.status = .Running := by rw [hs3_def]; simp [Arm64.State.advancePC, hs2_run]
    have hs3_mem : s3.mem = e.state.mem := by rw [hs3_def]; simp [Arm64.State.advancePC, hs2_mem]
    have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (4 * 3) := by
      rw [hs3_def, Arm64.State.advancePC]; dsimp only; rw [hs2_pc, bitvec_add_assoc_nat]
    have hs3_sp : s3.sp = e.state.sp := by rw [hs3_def]; simp [Arm64.State.advancePC, hs2_sp]
    have hs3_reg : ∀ r, s3.readReg64 r = s2.readReg64 r := fun r => by
      rw [hs3_def]; simp [Arm64.State.advancePC, Arm64.State.readReg64]
    have hs3_loaded : e.prog.CodeLoaded s3.mem := hs3_mem ▸ hadm.loaded
    have hf3 : e.prog.fetchMem s3.mem s3.pc = some inst3 := by
      rw [hs3_pc, codeLoaded_fetchMem hs3_loaded himg (by omega), decode_word_at 3 (by omega)]; rfl
    let s4 := e.prog.evalInst inst3 s3
    have hs4_def : s4 = ((s3.writeReg .W64 (.gpr 3#5) 0xffffffff#64).advancePC) := by
      dsimp only [s4, Arm64.Program.evalInst, inst3]
      simp [Arm64.execInstWithSvc, execLogicalImm, evalLogical, Arm64.State.readReg, Arm64.State.readReg64]
    have hs4_run : s4.status = .Running := by
      rw [hs4_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg, Arm64.State.writeReg64, hs3_run]
    have hs4_mem : s4.mem = e.state.mem := by
      rw [hs4_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg, Arm64.State.writeReg64, hs3_mem]
    have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (4 * 4) := by
      rw [hs4_def, Arm64.State.advancePC, Arm64.State.writeReg, Arm64.State.writeReg64]
      dsimp only; rw [hs3_pc, bitvec_add_assoc_nat]
    have hs4_sp : s4.sp = e.state.sp := by
      rw [hs4_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg, Arm64.State.writeReg64, hs3_sp]
    have hs4_x3 : s4.readReg64 (.gpr 3#5) = 0xffffffff#64 := by
      rw [hs4_def]; dsimp only [Arm64.State.advancePC, Arm64.State.writeReg]
      exact readReg64_writeReg64_eq _ 3#5 0xffffffff#64 (by decide)
    have hs4_ne : ∀ j : BitVec 5, j ≠ 3#5 → s4.readReg64 (.gpr j) = s3.readReg64 (.gpr j) := by
      intro j hj
      rw [hs4_def]; dsimp only [Arm64.State.advancePC, Arm64.State.writeReg]
      exact readReg64_writeReg64_ne _ _ _ _ hj
    have hs4_loaded : e.prog.CodeLoaded s4.mem := hs4_mem ▸ hadm.loaded
    have hs4_x1 : s4.readReg64 (.gpr 1#5) = addr a.out := by
      rw [hs4_ne 1#5 (by decide), hs3_reg, hs2_reg, hs1_ne 1#5 (by decide), hx1]
    have hs4_saved : ∀ k, 19 ≤ k → k ≤ 29 → s4.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
      intro k hk1 hk2; dsimp only [argReg]
      rw [hs4_ne _ (gpr_nat_ne k 3 (by omega) (by omega) (by omega)), hs3_reg, hs2_reg,
        hs1_ne _ (gpr_nat_ne k 2 (by omega) (by omega) (by omega))]
    have hs4_x18 : s4.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) := by
      dsimp only [argReg]
      rw [hs4_ne 18#5 (by decide), hs3_reg, hs2_reg, hs1_ne 18#5 (by decide)]
    have hs4_x30 : s4.readReg64 (.gpr 30#5) = ret e := by
      rw [hs4_ne 30#5 (by decide), hs3_reg, hs2_reg, hs1_ne 30#5 (by decide)]; rfl
    obtain ⟨f, evs_ep, hwalk_ep, events_ep, hlen_ep, hdr_ep, hdw_ep, hcalls_ep, hstk_ep,
      hmem_ep, hpc_ep, hsp_ep, hsaved_ep, hx18_ep, hx0_ep⟩ :=
      eval_str_ret e s4 a 0xffffffff#64 4 (by omega) himg htb hmk rfl rfl rfl
        hs4_run hs4_loaded hs4_pc hs4_sp hs4_x1 hs4_x3 hs4_saved hs4_x18 hs4_x30
        (hs4_mem ▸ hcanW) hfitOut (fun p hp => hadm.dataApart p hp)
    let evs4 := [e.mkEvent inst0 e.state, e.mkEvent inst1 s1, e.mkEvent inst2 s2, e.mkEvent inst3 s3]
    have hwalk : DWalk e.prog e.mkEvent 0 e.state f (evs4 ++ evs_ep) :=
      dwalk_flat_step hadm.running hf0 rfl rfl
        (hs1_eq ▸ dwalk_flat_step hs1_run hf1 rfl rfl
          (hs2_eq ▸ dwalk_flat_step hs2_run hf2 rfl rfl
            (hs3_eq ▸ dwalk_flat_step hs3_run hf3 rfl rfl hwalk_ep)))
    have hev3 : e.mkEvent inst3 s3 = Event.mk s3.pc e.state.sp [] none := by
      rw [hmk]; simp [mkEv, inst3, Lantern.Models.ARM64.dataAccesses, callTarget, hs3_sp]
    have hmax_bv' : BitVec.ofNat 64 (ref (u64At m a.n)) = 0xffffffff#64 := by rw [hmax, ref_max]
    refine ⟨f, evs4 ++ evs_ep, hwalk, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hpc_ep, hsp_ep, hsaved_ep, hx18_ep, hx0_ep⟩
    · simp only [events_ep,evs4,hev0,hev1,hev2,hev3,hpc0,hs1_pc,hs2_pc,hs3_pc,rootEvents,ite_eq_left hmax] <;> rfl
    · simp [evs4, hlen_ep]
    · simp [evs4, hlen_ep, hmax]
    · simp only [dataBytes, evs4, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        hev0, hev1, hev2, hev3, List.append_nil, List.filter_append]
      rw [show (([⟨false, addr a.n, 8⟩] : List DataAccess).filter (fun x => x.write == false)).flatMap DataAccess.addresses =
        DataAccess.addresses ⟨false, addr a.n, 8⟩ from by simp]
      simpa [dataBytes] using hdr_ep
    · simp only [dataBytes, evs4, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        hev0, hev1, hev2, hev3, List.append_nil, List.filter_append]
      simpa [dataBytes] using hdw_ep
    · simp only [calls, evs4, List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
        hev0, hev1, hev2, hev3]
      exact hcalls_ep
    · simp only [stackUse, evs4, List.map_append, List.map_cons, List.map_nil, List.foldl_append,
        List.foldl_cons, List.foldl_nil, hev0, hev1, hev2, hev3,
        BitVec.sub_self, BitVec.toNat_zero, Nat.max_self]
      exact hstk_ep
    · rw [hmem_ep, hs4_mem, hmax_bv']
  · have hn_lt : nVal.toNat < 2 ^ 64 - 1 := by rw [hnVal_nat]; have := nVal.isLt; omega
    have hne : nVal ≠ 0xffffffffffffffff#64 := fun heq => by
      have := congrArg BitVec.toNat heq; rw [hnVal_nat] at this; exact hmax this
    have hne_t : ConditionHolds .NE s2.pstate = true := by
      rw [hs2_cond]; exact decide_eq_true hne
    obtain ⟨s3, hs3_eq⟩ : ∃ s3, s3 = e.prog.evalInst inst2 s2 := ⟨_, rfl⟩
    have hs3_def : s3 = s2.setPC (e.base + BitVec.ofNat 64 (4 * 7)) := by
      rw [hs3_eq]; dsimp only [Arm64.Program.evalInst, inst2]
      simp only [Arm64.execInstWithSvc, hne_t, ↓reduceIte, hs2_pc]
      rw [BitVec.add_assoc]; exact congrArg s2.setPC (congrArg (e.base + ·) (by decide))
    have hs3_run : s3.status = .Running := by rw [hs3_def]; simp [Arm64.State.setPC, hs2_run]
    have hs3_mem : s3.mem = e.state.mem := by rw [hs3_def]; simp [Arm64.State.setPC, hs2_mem]
    have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (4 * 7) := by rw [hs3_def]; rfl
    have hs3_sp : s3.sp = e.state.sp := by rw [hs3_def]; simp [Arm64.State.setPC, hs2_sp]
    have hs3_reg : ∀ r, s3.readReg64 r = s2.readReg64 r := fun r => by
      rw [hs3_def]; simp [Arm64.State.setPC, Arm64.State.readReg64]
    have hs3_loaded : e.prog.CodeLoaded s3.mem := hs3_mem ▸ hadm.loaded
    have hf7 : e.prog.fetchMem s3.mem s3.pc = some inst7 := by
      rw [hs3_pc, codeLoaded_fetchMem hs3_loaded himg (by omega), decode_word_at 7 (by omega)]; rfl
    obtain ⟨s4, hs4_eq⟩ : ∃ s4, s4 = e.prog.evalInst inst7 s3 := ⟨_, rfl⟩
    have hs4_def : s4 = ((s3.writeReg .W64 (.gpr 3#5) nVal).advancePC) := by
      rw [hs4_eq]; dsimp only [Arm64.Program.evalInst, inst7]
      have hxzr : s3.readReg64 .xzr = 0#64 := rfl
      simp [Arm64.execInstWithSvc, execLogicalShift, evalLogical, Arm64.State.readReg, hxzr,
        shiftVal_w64_lsl_0, hs3_reg, hs2_reg, hs1_x2, BitVec.zero_or]
    have hs4_run : s4.status = .Running := by
      rw [hs4_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg, Arm64.State.writeReg64, hs3_run]
    have hs4_mem : s4.mem = e.state.mem := by
      rw [hs4_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg, Arm64.State.writeReg64, hs3_mem]
    have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (4 * 8) := by
      rw [hs4_def, Arm64.State.advancePC, Arm64.State.writeReg, Arm64.State.writeReg64]
      dsimp only; rw [hs3_pc, bitvec_add_assoc_nat]
    have hs4_sp : s4.sp = e.state.sp := by
      rw [hs4_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg, Arm64.State.writeReg64, hs3_sp]
    have hs4_x3 : s4.readReg64 (.gpr 3#5) = nVal := by
      rw [hs4_def]; dsimp only [Arm64.State.advancePC, Arm64.State.writeReg]
      change (s3.writeReg64 (.gpr 3#5) nVal).readReg64 (.gpr 3#5) = nVal
      exact readReg64_writeReg64_eq s3 3#5 nVal (by decide)
    have hs4_ne : ∀ j : BitVec 5, j ≠ 3#5 → s4.readReg64 (.gpr j) = s3.readReg64 (.gpr j) := by
      intro j hj
      rw [hs4_def]; dsimp only [Arm64.State.advancePC, Arm64.State.writeReg]
      change (s3.writeReg64 (.gpr 3#5) nVal).readReg64 (.gpr j) = _
      exact readReg64_writeReg64_ne s3 3#5 j _ hj
    have hs4_loaded : e.prog.CodeLoaded s4.mem := hs4_mem ▸ hadm.loaded
    have hf8 : e.prog.fetchMem s4.mem s4.pc = some inst8 := by
      rw [hs4_pc, codeLoaded_fetchMem hs4_loaded himg (by omega), decode_word_at 8 (by omega)]; rfl
    obtain ⟨s5, hs5_eq⟩ : ∃ s5, s5 = e.prog.evalInst inst8 s4 := ⟨_, rfl⟩
    have hs5_def : s5 = ((s4.writeReg .W64 (.gpr 4#5) (nVal + 1#64)).advancePC) := by
      rw [hs5_eq]; dsimp only [Arm64.Program.evalInst, inst8]
      simp [Arm64.execInstWithSvc, execAddSubImm, evalAddSub, Arm64.State.readReg,
        hs4_ne 2#5 (by decide), hs3_reg, hs2_reg, hs1_x2,
        addWithCarry64_false_res]
    have hs5_run : s5.status = .Running := by
      rw [hs5_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg, Arm64.State.writeReg64, hs4_run]
    have hs5_mem : s5.mem = e.state.mem := by
      rw [hs5_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg, Arm64.State.writeReg64, hs4_mem]
    have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (4 * 9) := by
      rw [hs5_def, Arm64.State.advancePC, Arm64.State.writeReg, Arm64.State.writeReg64]
      dsimp only; rw [hs4_pc, bitvec_add_assoc_nat]
    have hs5_sp : s5.sp = e.state.sp := by
      rw [hs5_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg, Arm64.State.writeReg64, hs4_sp]
    have hs5_x4 : s5.readReg64 (.gpr 4#5) = nVal + 1#64 := by
      rw [hs5_def]; dsimp only [Arm64.State.advancePC, Arm64.State.writeReg]
      change (s4.writeReg64 (.gpr 4#5) (nVal + 1#64)).readReg64 (.gpr 4#5) = _
      exact readReg64_writeReg64_eq s4 4#5 (nVal + 1#64) (by decide)
    have hs5_ne : ∀ j : BitVec 5, j ≠ 4#5 → s5.readReg64 (.gpr j) = s4.readReg64 (.gpr j) := by
      intro j hj
      rw [hs5_def]; dsimp only [Arm64.State.advancePC, Arm64.State.writeReg]
      change (s4.writeReg64 (.gpr 4#5) (nVal + 1#64)).readReg64 (.gpr j) = _
      exact readReg64_writeReg64_ne s4 4#5 j _ hj
    have hs5_loaded : e.prog.CodeLoaded s5.mem := hs5_mem ▸ hadm.loaded
    have hf9 : e.prog.fetchMem s5.mem s5.pc = some inst9 := by
      rw [hs5_pc, codeLoaded_fetchMem hs5_loaded himg (by omega), decode_word_at 9 (by omega)]; rfl
    obtain ⟨s6, hs6_eq⟩ : ∃ s6, s6 = e.prog.evalInst inst9 s5 := ⟨_, rfl⟩
    have hs6_def : s6 = ((s5.writeReg .W64 (.gpr 4#5) ((nVal + 1#64) >>> 1)).advancePC) := by
      rw [hs6_eq]; dsimp only [Arm64.Program.evalInst, inst9]
      simp [Arm64.execInstWithSvc, execBitfield, evalBitfield_ubfm_1_63, Arm64.State.readReg,
        hs5_x4]
    have hs6_run : s6.status = .Running := by
      rw [hs6_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg, Arm64.State.writeReg64, hs5_run]
    have hs6_mem : s6.mem = e.state.mem := by
      rw [hs6_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg, Arm64.State.writeReg64, hs5_mem]
    have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (4 * 10) := by
      rw [hs6_def, Arm64.State.advancePC, Arm64.State.writeReg, Arm64.State.writeReg64]
      dsimp only; rw [hs5_pc, bitvec_add_assoc_nat]
    have hs6_sp : s6.sp = e.state.sp := by
      rw [hs6_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg, Arm64.State.writeReg64, hs5_sp]
    have hs6_x4 : s6.readReg64 (.gpr 4#5) = (nVal + 1#64) >>> 1 := by
      rw [hs6_def]; dsimp only [Arm64.State.advancePC, Arm64.State.writeReg]
      exact readReg64_writeReg64_eq s5 4#5 ((nVal + 1#64) >>> 1) (by decide)
    have hs6_ne : ∀ j : BitVec 5, j ≠ 4#5 → s6.readReg64 (.gpr j) = s5.readReg64 (.gpr j) := by
      intro j hj
      rw [hs6_def]; dsimp only [Arm64.State.advancePC, Arm64.State.writeReg]
      exact readReg64_writeReg64_ne s5 4#5 j _ hj
    have hs6_loaded : e.prog.CodeLoaded s6.mem := hs6_mem ▸ hadm.loaded
    have hs6_x1 : s6.readReg64 (.gpr 1#5) = addr a.out := by
      rw [hs6_ne 1#5 (by decide), hs5_ne 1#5 (by decide), hs4_ne 1#5 (by decide), hs3_reg, hs2_reg,
        hs1_ne 1#5 (by decide), hx1]
    have hs6_x2 : s6.readReg64 (.gpr 2#5) = nVal := by
      rw [hs6_ne 2#5 (by decide), hs5_ne 2#5 (by decide), hs4_ne 2#5 (by decide), hs3_reg, hs2_reg, hs1_x2]
    have hs6_x3 : s6.readReg64 (.gpr 3#5) = nVal := by
      rw [hs6_ne 3#5 (by decide), hs5_ne 3#5 (by decide), hs4_x3]
    have hs6_saved : ∀ k, 19 ≤ k → k ≤ 29 → s6.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
      intro k hk1 hk2; dsimp only [argReg]
      rw [hs6_ne _ (gpr_nat_ne k 4 (by omega) (by omega) (by omega)),
        hs5_ne _ (gpr_nat_ne k 4 (by omega) (by omega) (by omega)),
        hs4_ne _ (gpr_nat_ne k 3 (by omega) (by omega) (by omega)),
        hs3_reg, hs2_reg, hs1_ne _ (gpr_nat_ne k 2 (by omega) (by omega) (by omega))]
    have hs6_x18 : s6.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) := by
      dsimp only [argReg]
      rw [hs6_ne 18#5 (by decide), hs5_ne 18#5 (by decide), hs4_ne 18#5 (by decide), hs3_reg, hs2_reg,
        hs1_ne 18#5 (by decide)]
    have hs6_x30 : s6.readReg64 (.gpr 30#5) = ret e := by
      rw [hs6_ne 30#5 (by decide), hs5_ne 30#5 (by decide), hs4_ne 30#5 (by decide), hs3_reg, hs2_reg,
        hs1_ne 30#5 (by decide)]; rfl
    let y0 : BitVec 64 := BitVec.ofNat 64 ((nVal.toNat + 1) / 2)
    have hy0_eq : (nVal + 1#64) >>> 1 = y0 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_add,
        show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
      simp only [y0, BitVec.toNat_ofNat, Nat.pow_one]
      rw [Nat.mod_eq_of_lt (by omega)]
    have hs6_x4' : s6.readReg64 (.gpr 4#5) = y0 := by rw [hs6_x4, hy0_eq]
    have hy0_nat : y0.toNat = (nVal.toNat + 1) / 2 := by
      simp only [y0, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    have hy0_lo : nVal.toNat.sqrt ≤ y0.toNat := by rw [hy0_nat]; exact sqrt_le_succ_div_two nVal.toNat
    have hy0_hi : y0.toNat ≤ 2 ^ 63 - 1 := by rw [hy0_nat]; omega
    have hy0_pos : y0.toNat < nVal.toNat → 1 ≤ y0.toNat := by intro hlt0; rw [hy0_nat] at hlt0 ⊢; omega
    obtain ⟨f, evs_loop, hwalk_loop, events_loop, hlen_loop, hdr_loop, hdw_loop, hcalls_loop, hstk_loop,
      hmem_loop, hpc_loop, hsp_loop, hsaved_loop, hx18_loop, hx0_loop⟩ :=
      eval_loop e a nVal himg htb hmk hn_lt hfitOut (fun p hp => hadm.dataApart p hp)
        nVal.toNat s6 nVal y0 rfl hs6_run hs6_loaded hs6_mem hs6_pc hs6_sp hs6_x1 hs6_x2 hs6_x3 hs6_x4'
        hs6_saved hs6_x18 hs6_x30 (hs6_mem ▸ hcanW) hy0_lo hy0_hi (fun h => ⟨by rw [hy0_nat, h], h⟩) hy0_pos
    let evs6 := [e.mkEvent inst0 e.state, e.mkEvent inst1 s1, e.mkEvent inst2 s2,
      e.mkEvent inst7 s3, e.mkEvent inst8 s4, e.mkEvent inst9 s5]
    have hwalk : DWalk e.prog e.mkEvent 0 e.state f (evs6 ++ evs_loop) :=
      dwalk_flat_step hadm.running hf0 rfl rfl
        (hs1_eq ▸ dwalk_flat_step hs1_run hf1 rfl rfl
          (hs2_eq ▸ dwalk_flat_step hs2_run hf2 rfl rfl
            (hs3_eq ▸ dwalk_flat_step hs3_run hf7 rfl rfl
              (hs4_eq ▸ dwalk_flat_step hs4_run hf8 rfl rfl
                (hs5_eq ▸ dwalk_flat_step hs5_run hf9 rfl rfl (hs6_eq ▸ hwalk_loop))))))
    have hev3 : e.mkEvent inst7 s3 = Event.mk s3.pc e.state.sp [] none := by
      rw [hmk]; simp [mkEv, inst7, Lantern.Models.ARM64.dataAccesses, callTarget, hs3_sp]
    have hev4 : e.mkEvent inst8 s4 = Event.mk s4.pc e.state.sp [] none := by
      rw [hmk]; simp [mkEv, inst8, Lantern.Models.ARM64.dataAccesses, callTarget, hs4_sp]
    have hev5 : e.mkEvent inst9 s5 = Event.mk s5.pc e.state.sp [] none := by
      rw [hmk]; simp [mkEv, inst9, Lantern.Models.ARM64.dataAccesses, callTarget, hs5_sp]
    have hbound : 6 + (5 + 7 * newtonCount nVal.toNat nVal.toNat y0.toNat) ≤ 459 := by
      have hcb := newtonCount_le nVal.toNat hn_lt
      rw [hy0_nat]; omega
    have href_eq : BitVec.ofNat 64 (newtonRun nVal.toNat nVal.toNat y0.toNat) =
        BitVec.ofNat 64 (ref (u64At m a.n)) := by
      rw [hy0_nat, newtonRun_eq_sqrt, hnVal_nat, ref_eq_sqrt _ (by rw [← hnVal_nat]; exact nVal.isLt)]
    refine ⟨f, evs6 ++ evs_loop, hwalk, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hpc_loop, hsp_loop, hsaved_loop, hx18_loop, hx0_loop⟩
    · simp only [events_loop,evs6,hev0,hev1,hev2,hev3,hev4,hev5,hpc0,hs1_pc,hs2_pc,hs3_pc,hs4_pc,hs5_pc,rootEvents,ite_eq_right hmax,hy0_nat,hnVal_nat] <;> rfl
    · simp only [List.length_append, hlen_loop]; exact hbound
    · simp only [List.length_append, hlen_loop, hy0_nat, hnVal_nat, hmax, ↓reduceIte]
      change 6 + (5 + 7 * _) = _; omega
    · simp only [dataBytes, evs6, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        hev0, hev1, hev2, hev3, hev4, hev5, List.append_nil, List.filter_append]
      rw [show (([⟨false, addr a.n, 8⟩] : List DataAccess).filter (fun x => x.write == false)).flatMap DataAccess.addresses =
        DataAccess.addresses ⟨false, addr a.n, 8⟩ from by simp]
      simpa [dataBytes] using hdr_loop
    · simp only [dataBytes, evs6, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        hev0, hev1, hev2, hev3, hev4, hev5, List.append_nil, List.filter_append]
      simpa [dataBytes] using hdw_loop
    · simp only [calls, evs6, List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
        hev0, hev1, hev2, hev3, hev4, hev5]
      exact hcalls_loop
    · simp only [stackUse, evs6, List.map_append, List.map_cons, List.map_nil, List.foldl_append,
        List.foldl_cons, List.foldl_nil, hev0, hev1, hev2, hev3, hev4, hev5,
        BitVec.sub_self, BitVec.toNat_zero, Nat.max_self]
      exact hstk_loop
    · rw [hmem_loop, href_eq]

private theorem within_of_mem_addresses {base : Nat} (hfit : Fits base 8) :
    ∀ p ∈ DataAccess.addresses ⟨wr, addr base, 8⟩, Within base 8 p := by
  intro p hp
  simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
  rcases hp with ⟨j, hj, rfl⟩
  unfold Within addr
  have hb64 : base < 2 ^ 64 := by unfold Fits at hfit; omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hb64, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
    Nat.mod_eq_of_lt (by unfold Fits at hfit; omega)]
  omega

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a ent adm
  obtain ⟨f, evs, hwalk, _, hbound, _, hdr, hdw, hcalls, hstk, hmem, hpc, hsp, hsaved, hx18, hx0⟩ :=
    exec_run ent adm
  refine ⟨⟨f, project e f evs, ⟨evs, hwalk, rfl⟩⟩, ?_⟩
  intro f' run hexec
  rcases hexec with ⟨evs', hevs', rfl⟩
  obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk hevs'
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · -- 1. result
    simp only [project, hx0]
    refine ⟨rfl, ref_lt (u64At m a.n) (u64At_lt m a.n), ?_⟩
    rw [hmem]
    have h := readLE_write64 e.state.mem a.out (BitVec.ofNat 64 (ref (u64At m a.n))) ent.2.2.2.1
    simpa [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (ref_lt (u64At m a.n) (u64At_lt m a.n))] using h
  · -- 2. writes
    intro p hp
    change p ∈ dataBytes e true evs at hp
    rw [hdw] at hp
    simp only [List.mem_filter] at hp
    exact Or.inl (within_of_mem_addresses ent.2.2.2.1 p hp.1)
  · -- 3. reads
    intro p hp
    change p ∈ dataBytes e false evs at hp
    rw [hdr] at hp
    simp only [List.mem_filter] at hp
    exact Or.inl (within_of_mem_addresses ent.2.2.1 p hp.1)
  · -- 4. unchanged
    intro p hnw _ _
    show f.mem.read8 p = m p
    rw [hmem, read8_write64_outside _ _ _ _ ent.2.2.2.1 hnw]
    exact adm.2.memory p
  · -- 5. rollback
    intro hne; exfalso; apply hne; simp [project, hx0]
  · -- 6. noFailedEffects
    intro _; rfl
  · -- 7. calls
    intro c hc; simp only [project, hcalls] at hc; cases hc
  · -- 8. stack
    show stackUse e evs ≤ 0; rw [hstk]; decide
  · -- 9. steps
    show evs.length ≤ 459; exact hbound
  · -- 10. effects
    rfl
  · -- 11. Returned
    exact ⟨hpc, hsp, hsaved, hx18⟩

private theorem readLE_eq_of_bytes (m1 m2 : Lantern.Reference.Memory) :
    ∀ w a, (∀ i < w, byteAt m1 (a + i) = byteAt m2 (a + i)) → readLE m1 a w = readLE m2 a w
  | 0, _, _ => rfl
  | w + 1, a, h => by
    unfold readLE
    have h0 : byteAt m1 a = byteAt m2 a := by simpa using h 0 (by omega)
    have hrest : readLE m1 (a + 1) w = readLE m2 (a + 1) w :=
      readLE_eq_of_bytes m1 m2 w (a + 1) (fun i hi => by
        rw [Nat.add_assoc]; exact h (1 + i) (by omega))
    rw [h0, hrest]

private theorem u64At_eq_of_readable {m1 m2 : Lantern.Reference.Memory} {a : Args}
    (hfit : Fits a.n 8) (heq : ∀ p, spec.readable m1 a p → m1 p = m2 p) :
    u64At m1 a.n = u64At m2 a.n := by
  apply readLE_eq_of_bytes m1 m2 8 a.n
  intro i hi
  unfold byteAt
  congr 1
  apply heq
  show Lantern.Contract.bytes a.n 8 (Lantern.Reference.addr (a.n + i))
  unfold Lantern.Contract.bytes Within Lantern.Reference.addr
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit; omega)]
  omega

private theorem rootEvents_agree {e d : Env} (a : Args) (n : Nat)
    (hb : e.base = d.base) (hs : e.state.sp = d.state.sp) : rootEvents e a n = rootEvents d a n := by
  have same : ∀ k, loopEvents e a k = loopEvents d a k := by
    intro k
    induction k with
    | zero => simp only [loopEvents, finalEvents, flatEvent,hb,hs]
    | succ k ih => simp only [loopEvents,flatEvent,hb,hs,ih]
  simp only [rootEvents,finalEvents,flatEvent,hb,hs,same]

def controlExecution (e : Env) (f : Arm64.State) (pcs : List (BitVec 64)) : Prop :=
  ∃ tr, DWalk e.prog e.mkEvent 0 e.state f tr ∧ pcs = tr.map Event.pc

theorem controlTrace :
    ∀ (e d : machine.Env) (m n : Lantern.Reference.Memory) (a : Args)
      (f g : machine.Final) (xs ys : List Lantern.Reference.Address),
      spec.entry m a → spec.entry n a →
      machine.admissible e m a → machine.admissible d n a → machine.samePublic e d →
      (∀ p, spec.readable m a p → ¬spec.secret m a p → m p = n p) →
      controlExecution e f xs → controlExecution d g ys → xs = ys := by
  intro (e1 : Env) (e2 : Env) m1 m2 a f1 f2 x y ent1 ent2 adm1 adm2 hpub hmem hexec1 hexec2
  obtain ⟨_, _, hwalk1, events1, _⟩ := exec_run ent1 adm1
  obtain ⟨_, _, hwalk2, events2, _⟩ := exec_run ent2 adm2
  rcases hexec1 with ⟨_, hevs1, rfl⟩
  rcases hexec2 with ⟨_, hevs2, rfl⟩
  obtain ⟨rfl,rfl⟩ := DWalk.unique hwalk1 hevs1
  obtain ⟨rfl,rfl⟩ := DWalk.unique hwalk2 hevs2
  have hn : u64At m1 a.n = u64At m2 a.n :=
    u64At_eq_of_readable ent1.2.2.1 (fun p hp => hmem p hp False.elim)
  rw [events1,events2,hn,rootEvents_agree a _ hpub.1 hpub.2.2.2.2.2.1]

theorem publicTrace : spec.PublicTrace machine := by
  intro (e1 : Env) (e2 : Env) m1 m2 a (f1 : Arm64.State) (f2 : Arm64.State) r1 r2 ent1 ent2 adm1 adm2 hpub hmem hexec1 hexec2
  obtain ⟨f1', evs1, hwalk1, _, _, hlen1, hdr1, hdw1, hcalls1, hstk1, _, _, _, _, _, _⟩ :=
    exec_run ent1 adm1
  obtain ⟨f2', evs2, hwalk2, _, _, hlen2, hdr2, hdw2, hcalls2, hstk2, _, _, _, _, _, _⟩ :=
    exec_run ent2 adm2
  rcases hexec1 with ⟨evs1', hevs1', rfl⟩
  rcases hexec2 with ⟨evs2', hevs2', rfl⟩
  obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk1 hevs1'
  obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk2 hevs2'
  rcases hpub with ⟨hbase, htb, _, hsb, _, hsp, _⟩
  have hpred_eq : (fun p : BitVec 64 =>
      !decide (Lantern.Proofs.ARM64.Contract.stack e1 p) &&
      !decide (Lantern.Proofs.ARM64.Contract.image e1 p)) =
      (fun p : BitVec 64 =>
      !decide (Lantern.Proofs.ARM64.Contract.stack e2 p) &&
      !decide (Lantern.Proofs.ARM64.Contract.image e2 p)) := by
    funext p; simp [Lantern.Proofs.ARM64.Contract.stack, Lantern.Proofs.ARM64.Contract.image,
      hsp, hsb, hbase, htb]
  have hu : u64At m1 a.n = u64At m2 a.n :=
    u64At_eq_of_readable ent1.2.2.1 (fun p hp => hmem p hp False.elim)
  refine ⟨?_, ?_, ?_, rfl, ?_⟩
  · simp only [project, hdr1, hdr2, hpred_eq]
  · simp only [project, hdw1, hdw2, hpred_eq]
  · simp only [project, hcalls1, hcalls2]
  · simp only [project, hlen1, hlen2, hu]

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let a0 : Args := ⟨0x20000, 0x30000⟩
  let base0 : BitVec 64 := 0x10000#64
  let sp0 : BitVec 64 := 0x40000#64
  let lr0 : BitVec 64 := 0x50000#64
  let prog0 : Arm64.Program := Arm64.Program.ofWords base0 words0.toList
  let mem0 : Arm64.Memory :=
    Arm64.Memory.ofFn
      (fun p => if (p - base0).toNat < 80 then prog0.code[(p - base0).toNat]! else 0#8)
      (fun p =>
        if (p - base0).toNat < 80 then some Arm64.Perm.rx
        else if (p - 0x20000#64).toNat < 8 then some Arm64.Perm.ro
        else if (p - 0x30000#64).toNat < 8 then some Arm64.Perm.rw
        else none)
  let regs0 : Arm64.RegFile :=
    ((Arm64.RegFile.empty.write 0#5 0x20000#64).write 1#5 0x30000#64).write 30#5 lr0
  let st0 : Arm64.State :=
    { regs := regs0
      sp := sp0
      pc := base0
      mem := mem0
      status := .Running }
  let e0 : Env :=
    { state := st0
      prog := prog0
      base := base0
      textBytes := 80
      calleeName := fun _ => "?"
      mkEvent := mkEv
      stackBytes := 0
      entryOffset := 0 }
  let m0 : Lantern.Reference.Memory := fun p => mem0.read8 p
  refine ⟨e0, m0, a0, ?_, ?_⟩
  · refine ⟨by decide, by decide, by unfold Fits; decide, by unfold Fits; decide, ?_⟩
    left; decide
  · have hcode_len : prog0.code.length = 80 := by decide
    have hloaded : prog0.CodeLoaded mem0 := by
      unfold Arm64.Program.CodeLoaded
      refine ⟨by decide, by rw [hcode_len]; decide, fun i hi => ?_⟩
      have hi80 : i < 80 := by rw [← hcode_len]; exact hi
      have hbase_eq : prog0.base = base0 := rfl
      have hsub : (prog0.base + BitVec.ofNat 64 i - base0).toNat = i := by
        rw [hbase_eq, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : i < 2 ^ 64)]
      simp only [mem0, Arm64.Memory.ofFn, Arm64.Memory.read8, Arm64.Memory.perm,
        Arm64.Memory.isLazyFree, hsub, hi80, ↓reduceIte]
      refine ⟨?_, rfl, rfl⟩
      rw [getElem!_pos]
    have hv0 : ⟨none, .mainnet, some .phase0, 0⟩ ∈ variants := by decide
    have himg0 : HasImage e0 ⟨none, .mainnet, some .phase0, 0⟩ :=
      ⟨rfl, rfl, rfl, rfl, fun off hoff => by
        simp only [List.mem_map, List.mem_range] at hoff
        rcases hoff with ⟨i, hi, rfl⟩
        rcases (by omega :
          i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨
          i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨
          i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨
          i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl, rfl⟩
    have hreadP : ∀ p, spec.readable m0 a0 p → mem0.canRead p 1 = true := by
      intro p hp
      change 0x20000 ≤ p.toNat ∧ p.toNat < 0x20000 + 8 at hp
      have hsub1 : ¬(p - base0).toNat < 80 := by
        have hle : base0 ≤ p := by simpa [BitVec.le_def, base0] using (by omega : 0x10000 ≤ p.toNat)
        rw [BitVec.toNat_sub_of_le hle]; change ¬(p.toNat - 0x10000 < 80); omega
      have hsub2 : (p - 0x20000#64).toNat < 8 := by
        have hle : 0x20000#64 ≤ p := by simpa [BitVec.le_def] using hp.1
        rw [BitVec.toNat_sub_of_le hle]; change p.toNat - 0x20000 < 8; omega
      simp only [mem0, Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
        Arm64.Memory.ofFn, Arm64.Memory.perm, Arm64.Memory.isLazyFree, Bool.and_true]
      rw [ite_eq_right_of_eq_false _ _ (eq_false hsub1), ite_eq_left_of_eq_true _ _ (eq_true hsub2)]
      simp [Arm64.Perm.ro, Arm64.Perm.rwx]
    have hwriteP : ∀ p, spec.writable m0 a0 p → mem0.canRead p 1 = true ∧ mem0.canWrite p 1 = true := by
      intro p hp
      change 0x30000 ≤ p.toNat ∧ p.toNat < 0x30000 + 8 at hp
      have hsub1 : ¬(p - base0).toNat < 80 := by
        have hle : base0 ≤ p := by simpa [BitVec.le_def, base0] using (by omega : 0x10000 ≤ p.toNat)
        rw [BitVec.toNat_sub_of_le hle]; change ¬(p.toNat - 0x10000 < 80); omega
      have hsub2 : ¬(p - 0x20000#64).toNat < 8 := by
        have hle : 0x20000#64 ≤ p := by simpa [BitVec.le_def] using (by omega : 0x20000 ≤ p.toNat)
        rw [BitVec.toNat_sub_of_le hle]; change ¬(p.toNat - 0x20000 < 8); omega
      have hsub3 : (p - 0x30000#64).toNat < 8 := by
        have hle : 0x30000#64 ≤ p := by simpa [BitVec.le_def] using hp.1
        rw [BitVec.toNat_sub_of_le hle]; change p.toNat - 0x30000 < 8; omega
      simp only [mem0, Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm,
        Arm64.Memory.allNoLazyFree, Arm64.Memory.ofFn, Arm64.Memory.perm, Arm64.Memory.isLazyFree, Bool.and_true]
      rw [ite_eq_right_of_eq_false _ _ (eq_false hsub1), ite_eq_right_of_eq_false _ _ (eq_false hsub2),
        ite_eq_left_of_eq_true _ _ (eq_true hsub3)]
      simp [Arm64.Perm.rw, Arm64.Perm.rwx]
    refine ⟨⟨_, hv0, himg0⟩, ⟨hloaded, by decide, rfl, rfl, fun _ => rfl, by decide, ?_, ?_,
      by decide, rfl, by decide, ?_, ?_, ?_, hreadP, hwriteP⟩⟩
    · intro i hi
      have hi2 : i < 2 := hi
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
        simp [e0, st0, regs0, argList, a0, argReg, Arm64.State.readReg64,
          Arm64.RegFile.write, Arm64.RegFile.read]
    · intro x hx
      simp [argList] at hx
      rcases hx with rfl | rfl <;> decide
    · intro p hp
      exfalso; revert hp; simp [stack, e0]
    · intro p hp hw
      change 0x30000 ≤ p.toNat ∧ p.toNat < 0x30000 + 8 at hp
      change Within 0x10000 80 p at hw
      unfold Within at hw
      omega
    · intro p hp
      exfalso; revert hp; simp [stack, e0]

end Lantern.ARM64.lantern_integer_squareroot
