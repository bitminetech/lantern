import LanternReference.ComputeEpochAtSlot
import LanternModels.ARM64.lantern_compute_epoch_at_slotImage
import LanternProofs.ARM64.Contract

/-!
Formal verification of `lantern_compute_epoch_at_slot` on ARM64 across all
presets (`mainnet`, `minimal`) and forks (`phase0`..`gloas`).

Proves all 7 `ARCHITECTURE.md` §8 guarantees via `spec.Equal .arm64 stepBound machine`,
`spec.PublicTrace machine`, and `nonVacuity`, with zero `sorry` and zero custom axioms.
-/
namespace Lantern.ARM64.lantern_compute_epoch_at_slot

open Arm64
open Lantern.Models
open Lantern.Models.ARM64
open Lantern.Models.ARM64.lantern_compute_epoch_at_slot
open Lantern.Proofs.ARM64.Contract
open Lantern.Reference
open Lantern.Reference.ComputeEpochAtSlot

def stepBound (_m : Lantern.Reference.Memory) (_a : Args) : Nat := 5

def presetWords : Preset → Array (BitVec 32)
  | .mainnet => words0
  | .minimal => words1

def callTarget (i : Arm64.Instr) (s : Arm64.State) : Option (BitVec 64) :=
  match i with
  | .bl imm => some (s.pc + (imm.signExtend 64 <<< 2))
  | .blr rn => some (s.readReg64 rn)
  | _ => none

def mkEv (i : Arm64.Instr) (s : Arm64.State) : Event :=
  { pc := s.pc, low := s.sp, accesses := Lantern.Models.ARM64.dataAccesses i s, target := callTarget i s }

def HasImage (e : Env) (v : Variant) : Prop :=
  e.textBytes = 20 ∧
  e.entryOffset = 0 ∧
  e.prog.base = e.base ∧
  e.prog.code = (presetWords v.preset).toList.flatMap Arm64.Program.wordToBytesLE ∧
  (∀ off, off ∈ [0, 4, 8, 12, 16] → e.prog.externAt? (e.base + BitVec.ofNat 64 off) = none) ∧
  e.mkEvent = mkEv

def fixEnv (e : Env) : Prop :=
  ∃ v ∈ variants, HasImage e v

def PresetMatch (e : Env) (p : Preset) : Prop :=
  ∃ v ∈ variants, v.preset = p ∧ HasImage e v

def machine : Lantern.Contract.Machine Args :=
  let base := Lantern.Proofs.ARM64.Contract.machine spec argList fixEnv
  { base with admissible := fun e m a => base.admissible e m a ∧ PresetMatch e a.preset }

/-! ## Concrete instructions -/

def inst0 : Arm64.Instr :=
  .ldr .W64 .X64 false (.gpr 2#5) (.Offset (.gpr 0#5) 0#64)

def inst1 (p : Preset) : Arm64.Instr :=
  .bitfield .W64 .UBFM (.gpr 2#5) (.gpr 2#5) (if p = .mainnet then 5 else 3) 63

def inst2 : Arm64.Instr :=
  .str .X64 (.gpr 2#5) (.Offset (.gpr 1#5) 0#64)

def inst3 : Arm64.Instr :=
  .moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0

def inst4 : Arm64.Instr :=
  .ret (.gpr 30#5)

theorem decode_word0 : Arm64.decode 0xf9400002#32 = some inst0 := by decide
theorem decode_word1_mainnet : Arm64.decode 0xd345fc42#32 = some (inst1 .mainnet) := by decide
theorem decode_word1_minimal : Arm64.decode 0xd343fc42#32 = some (inst1 .minimal) := by decide
theorem decode_word2 : Arm64.decode 0xf9000022#32 = some inst2 := by decide
theorem decode_word3 : Arm64.decode 0xd2800000#32 = some inst3 := by decide
theorem decode_word4 : Arm64.decode 0xd65f03c0#32 = some inst4 := by decide

theorem decode_presetWord (p : Preset) (idx : Nat) (hidx : idx < 5) :
    Arm64.decode ((presetWords p)[idx]!) =
      match idx with
      | 0 => some inst0
      | 1 => some (inst1 p)
      | 2 => some inst2
      | 3 => some inst3
      | 4 => some inst4
      | _ => none := by
  cases p <;>
    rcases (by omega : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4) with
      rfl | rfl | rfl | rfl | rfl <;>
    simp [presetWords, words0, words1,
      decode_word0, decode_word1_mainnet, decode_word1_minimal, decode_word2, decode_word3, decode_word4]

/-! ## BitVec / memory / register helpers -/

def addr (n : Nat) : BitVec 64 := BitVec.ofNat 64 n

theorem bitvec_add_assoc_nat (a : BitVec 64) (x y : Nat) :
    a + BitVec.ofNat 64 x + BitVec.ofNat 64 y = a + BitVec.ofNat 64 (x + y) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem join_word_bytes (w : BitVec 32) :
    w.extractLsb' 24 8 ++ w.extractLsb' 16 8 ++ w.extractLsb' 8 8 ++ w.extractLsb' 0 8 = w := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [BitVec.getElem_append, BitVec.getElem_extractLsb']
  by_cases h1 : i < 8
  · simp [h1, BitVec.getLsbD_eq_getElem, hi]
  · by_cases h2 : i - 8 < 8
    · simp [h1, h2, show 8 + (i - 8) = i by omega, BitVec.getLsbD_eq_getElem, hi]
    · by_cases h3 : i - 8 - 8 < 8
      · simp [h1, h2, h3, show 16 + (i - 8 - 8) = i by omega, BitVec.getLsbD_eq_getElem, hi]
      · simp [h1, h2, h3, show 24 + (i - 8 - 8 - 8) = i by omega, BitVec.getLsbD_eq_getElem, hi]

theorem read8_write8_eq (m : Arm64.Memory) (a : BitVec 64) (v : BitVec 8) :
    (m.write8 a v).read8 a = v := by
  simp [Arm64.Memory.write8, Arm64.Memory.read8]

theorem read8_write8_ne (m : Arm64.Memory) (a p : BitVec 64) (v : BitVec 8) (h : p ≠ a) :
    (m.write8 a v).read8 p = m.read8 p := by
  simp [Arm64.Memory.write8, Arm64.Memory.read8, h]

theorem perm_write8_eq (m : Arm64.Memory) (a p : BitVec 64) (v : BitVec 8) :
    (m.write8 a v).perm p = m.perm p := by
  by_cases ha : p = a
  · subst ha
    simp only [Arm64.Memory.write8, Arm64.Memory.perm, Arm64.Memory.rawPerm, ↓reduceIte]
    cases hc : m.cells p with
    | none => simp
    | some cell => rcases cell with ⟨op, b⟩; cases op <;> simp [Arm64.Perm.rwx]
  · simp [Arm64.Memory.write8, Arm64.Memory.perm, ha]

theorem perm_write64 (m : Arm64.Memory) (a p v : BitVec 64) :
    (m.write64 a v).perm p = m.perm p := by
  simp only [Arm64.Memory.write64, perm_write8_eq]

theorem isLazyFree_write8 (m : Arm64.Memory) (a p : BitVec 64) (v : BitVec 8)
    (h : m.isLazyFree p = false) :
    (m.write8 a v).isLazyFree p = false := by
  by_cases ha : p = a
  · subst ha
    simp only [Arm64.Memory.write8, Arm64.Memory.isLazyFree, Arm64.Memory.rawPerm, ↓reduceIte]
    cases hc : m.cells p with
    | none => simp
    | some cell => rcases cell with ⟨op, b⟩; cases op <;> simp
  · simp [Arm64.Memory.write8, Arm64.Memory.isLazyFree, ha]; exact h

theorem isLazyFree_write64 (m : Arm64.Memory) (a p v : BitVec 64) (h : m.isLazyFree p = false) :
    (m.write64 a v).isLazyFree p = false := by
  simp only [Arm64.Memory.write64]
  repeat apply isLazyFree_write8
  exact h

theorem ne_of_not_within64 {a p : BitVec 64} {n k : Nat} (hnot : ¬Within a.toNat n p)
    (hk : k < n) (ha : a.toNat + n ≤ 2 ^ 64) : p ≠ a + BitVec.ofNat 64 k := by
  intro heq
  apply hnot
  unfold Within
  rw [heq, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : a.toNat + k < 2 ^ 64)]
  omega

theorem read8_write64_outside (m : Arm64.Memory) (a : Nat) (v : BitVec 64) (p : BitVec 64)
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

theorem read8_write64_at (m : Arm64.Memory) (a v : BitVec 64) (k : Nat) (hk : k < 8) :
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

theorem readLE_read64 (m : Arm64.Memory) (a : Nat) (hfit : Fits a 8) :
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

theorem readLE_write64 (m : Arm64.Memory) (a : Nat) (v : BitVec 64) (hfit : Fits a 8) :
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

theorem canRead_8_of_bytes (m : Arm64.Memory) (ea : BitVec 64)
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

theorem canWrite_8_of_bytes (m : Arm64.Memory) (ea : BitVec 64)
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

theorem readReg64_writeReg64_ne (s : Arm64.State) (i j : BitVec 5) (v : BitVec 64) (hne : j ≠ i) :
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

theorem readReg64_writeReg64_eq (s : Arm64.State) (i : BitVec 5) (v : BitVec 64) (hi : i ≠ 31#5) :
    (s.writeReg64 (.gpr i) v).readReg64 (.gpr i) = v := by
  have hi31b : (i == 31#5) = false := beq_false_of_ne hi
  simp [Arm64.State.readReg64, Arm64.State.writeReg64, hi31b, Arm64.RegFile.write, Arm64.RegFile.read]

theorem gpr_nat_ne (k m : Nat) (hk : k < 32) (hm : m < 32) (hne : k ≠ m) :
    BitVec.ofNat 5 k ≠ BitVec.ofNat 5 m := by
  intro heq
  have h1 := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hm] at h1
  exact hne h1

theorem codeLoaded_fetchMem {e : Env} {p : Preset} {m : Arm64.Memory} {idx : Nat}
    (hcl : e.prog.CodeLoaded m)
    (himg : e.prog.base = e.base ∧
            e.prog.code = (presetWords p).toList.flatMap Arm64.Program.wordToBytesLE ∧
            (∀ off, off ∈ [0, 4, 8, 12, 16] → e.prog.externAt? (e.base + BitVec.ofNat 64 off) = none))
    (hidx : idx < 5) :
    e.prog.fetchMem m (e.base + BitVec.ofNat 64 (4 * idx)) =
      Arm64.decode ((presetWords p)[idx]!) := by
  unfold Arm64.Program.CodeLoaded at hcl
  rcases hcl with ⟨hbase4, hnoWrap, hbytes⟩
  rw [himg.1] at hbase4
  rw [himg.1, himg.2.1] at hnoWrap hbytes
  have hlen : ((presetWords p).toList.flatMap Arm64.Program.wordToBytesLE).length = 20 := by
    cases p <;> decide
  have hext : e.prog.externAt? (e.base + BitVec.ofNat 64 (4 * idx)) = none := by
    apply himg.2.2 (4 * idx)
    rcases (by omega : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4) with
      rfl | rfl | rfl | rfl | rfl <;> decide
  have hpc_nat : (e.base + BitVec.ofNat 64 (4 * idx)).toNat = e.base.toNat + 4 * idx := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 4 * idx < 2 ^ 64),
      Nat.mod_eq_of_lt (by rw [hlen] at hnoWrap; omega)]
  have halign : (e.base + BitVec.ofNat 64 (4 * idx)).toNat % 4 = 0 := by
    rw [hpc_nat]; omega
  have hcell : ∀ k < 4,
      m.read8 (e.base + BitVec.ofNat 64 (4 * idx) + BitVec.ofNat 64 k) =
        ((presetWords p)[idx]!).extractLsb' (8 * k) 8 ∧
      m.perm (e.base + BitVec.ofNat 64 (4 * idx) + BitVec.ofNat 64 k) = some Arm64.Perm.rx := by
    intro k hk
    rw [bitvec_add_assoc_nat]
    have hbi := hbytes (4 * idx + k) (by rw [hlen]; omega)
    refine ⟨?_, hbi.2.1⟩
    rw [hbi.1]
    cases p <;>
      rcases (by omega : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4) with
        rfl | rfl | rfl | rfl | rfl <;>
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
      rfl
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
  have r0 : m.read8 (e.base + BitVec.ofNat 64 (4 * idx) + 0#64) =
      ((presetWords p)[idx]!).extractLsb' 0 8 := by
    simpa [BitVec.add_zero] using (hcell 0 (by omega)).1
  have r1 : m.read8 (e.base + BitVec.ofNat 64 (4 * idx) + 1#64) =
      ((presetWords p)[idx]!).extractLsb' 8 8 := (hcell 1 (by omega)).1
  have r2 : m.read8 (e.base + BitVec.ofNat 64 (4 * idx) + 2#64) =
      ((presetWords p)[idx]!).extractLsb' 16 8 := (hcell 2 (by omega)).1
  have r3 : m.read8 (e.base + BitVec.ofNat 64 (4 * idx) + 3#64) =
      ((presetWords p)[idx]!).extractLsb' 24 8 := (hcell 3 (by omega)).1
  have hread32 : m.read32 (e.base + BitVec.ofNat 64 (4 * idx)) = (presetWords p)[idx]! := by
    simp only [Arm64.Memory.read32, r0, r1, r2, r3]
    exact join_word_bytes ((presetWords p)[idx]!)
  simp only [Arm64.Program.fetchMem, hext, Option.isSome_none, halign, hexec, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false, hread32]

theorem codeLoaded_write64_outside {e : Env} {m : Arm64.Memory} (hcl : e.prog.CodeLoaded m)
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

/-! ## Execution proof -/

theorem exec_run {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ent : spec.entry m a) (adm : machine.admissible e m a) :
    ∃ s1 s2 s3 s4 s5,
      s1 = e.prog.evalInst inst0 e.state ∧
      s2 = e.prog.evalInst (inst1 a.preset) s1 ∧
      s3 = e.prog.evalInst inst2 s2 ∧
      s4 = e.prog.evalInst inst3 s3 ∧
      s5 = e.prog.evalInst inst4 s4 ∧
      DWalk e.prog e.mkEvent 0 e.state s5
        [e.mkEvent inst0 e.state, e.mkEvent (inst1 a.preset) s1, e.mkEvent inst2 s2,
         e.mkEvent inst3 s3, e.mkEvent inst4 s4] ∧
      e.mkEvent = mkEv ∧
      e.textBytes = 20 ∧
      e.entryOffset = 0 ∧
      s1.sp = e.state.sp ∧
      s2.sp = e.state.sp ∧
      s3.sp = e.state.sp ∧
      s4.sp = e.state.sp ∧
      s5.sp = e.state.sp ∧
      s2.readReg64 (.gpr 1#5) = BitVec.ofNat 64 a.out ∧
      s5.mem = e.state.mem.write64 (BitVec.ofNat 64 a.out) (BitVec.ofNat 64 (ref a.preset (u64At m a.slot))) ∧
      s5.pc = ret e ∧
      (∀ k, 19 ≤ k → k ≤ 29 → s5.readReg64 (argReg k) = e.state.readReg64 (argReg k)) ∧
      s5.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) ∧
      s5.readReg64 (argReg 0) = 0#64 := by
  obtain ⟨⟨⟨v, hv, htb, heo, hpb, hpc_code, hext, hmk⟩, hadm⟩, ⟨vp, _, hvp, _, _, hpb', hpc_code', _, _⟩⟩ := adm
  have heq_code : (presetWords vp.preset).toList.flatMap Arm64.Program.wordToBytesLE =
      (presetWords a.preset).toList.flatMap Arm64.Program.wordToBytesLE := by
    rw [hvp]
  have himg : e.prog.base = e.base ∧
      e.prog.code = (presetWords a.preset).toList.flatMap Arm64.Program.wordToBytesLE ∧
      (∀ off, off ∈ [0, 4, 8, 12, 16] → e.prog.externAt? (e.base + BitVec.ofNat 64 off) = none) :=
    ⟨hpb, hpc_code'.trans heq_code, hext⟩
  have hcode_len : e.prog.code.length = 20 := by
    rw [himg.2.1]; cases a.preset <;> decide
  have hfitSlot : Fits a.slot 8 := ent.2.2.1
  have hfitOut : Fits a.out 8 := ent.2.2.2.1
  have hx0 : e.state.readReg64 (.gpr 0#5) = BitVec.ofNat 64 a.slot := by
    simpa [argReg, argList] using hadm.argRegs 0 (by simp [argList])
  have hx1 : e.state.readReg64 (.gpr 1#5) = BitVec.ofNat 64 a.out := by
    simpa [argReg, argList] using hadm.argRegs 1 (by simp [argList])
  have hpc0 : e.state.pc = e.base + BitVec.ofNat 64 (4 * 0) := by
    rw [hadm.pc, heo]
  have hf0 : e.prog.fetchMem e.state.mem e.state.pc = some inst0 := by
    rw [hpc0, codeLoaded_fetchMem hadm.loaded himg (by omega), decode_presetWord _ _ (by omega)]; rfl
  -- Step 0: ldr x2, [x0]
  have hcanR : e.state.mem.canRead (BitVec.ofNat 64 a.slot) 8 = true := by
    apply canRead_8_of_bytes
    intro k hk
    apply hadm.readPerm
    show Within a.slot 8 (BitVec.ofNat 64 a.slot + BitVec.ofNat 64 k)
    unfold Within
    have ha : a.slot + 8 ≤ 2 ^ 64 := hfitSlot
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : a.slot < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : a.slot + k < 2 ^ 64)]
    omega
  let s1 := e.prog.evalInst inst0 e.state
  have hs1_def : s1 =
      ((e.state.writeReg .W64 (.gpr 2#5) (e.state.mem.read64 (BitVec.ofNat 64 a.slot))).advancePC) := by
    dsimp only [s1, Arm64.Program.evalInst, inst0]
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
  have hs1_x1 : s1.readReg64 (.gpr 1#5) = BitVec.ofNat 64 a.out := by
    rw [hs1_def]; dsimp only [Arm64.State.advancePC, Arm64.State.writeReg]
    change (e.state.writeReg64 (.gpr 2#5) _).readReg64 (.gpr 1#5) = _
    rw [readReg64_writeReg64_ne _ _ _ _ (by decide), hx1]
  have hs1_x2 : s1.readReg64 (.gpr 2#5) = e.state.mem.read64 (BitVec.ofNat 64 a.slot) := by
    rw [hs1_def]; dsimp only [Arm64.State.advancePC, Arm64.State.writeReg]
    change (e.state.writeReg64 (.gpr 2#5) _).readReg64 (.gpr 2#5) = _
    rw [readReg64_writeReg64_eq _ _ _ (by decide)]
  have hs1_keep : ∀ k < 32, k ≠ 2 → s1.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
    intro k hk hne2
    rw [hs1_def]; dsimp only [Arm64.State.advancePC, Arm64.State.writeReg, argReg]
    exact readReg64_writeReg64_ne _ _ _ _ (gpr_nat_ne k 2 hk (by omega) hne2)
  -- Step 1: lsr x2, x2, #log2
  have hf1 : e.prog.fetchMem s1.mem s1.pc = some (inst1 a.preset) := by
    rw [hs1_pc, hs1_mem, codeLoaded_fetchMem hadm.loaded himg (by omega), decode_presetWord _ _ (by omega)]; rfl
  let s2 := e.prog.evalInst (inst1 a.preset) s1
  have hs2_def : s2 =
      ((s1.writeReg .W64 (.gpr 2#5)
        (evalBitfield .W64 .UBFM (s1.readReg .W64 (.gpr 2#5)) (s1.readReg .W64 (.gpr 2#5))
          (if a.preset = .mainnet then 5 else 3) 63)).advancePC) := by
    dsimp only [s2, Arm64.Program.evalInst, inst1]
    simp [Arm64.execInstWithSvc, execBitfield]
  have hs2_run : s2.status = .Running := by
    rw [hs2_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg, Arm64.State.writeReg64, hs1_run]
  have hs2_mem : s2.mem = e.state.mem := by
    rw [hs2_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg, Arm64.State.writeReg64, hs1_mem]
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * 2) := by
    rw [hs2_def, Arm64.State.advancePC, Arm64.State.writeReg, Arm64.State.writeReg64]
    dsimp only; rw [hs1_pc, bitvec_add_assoc_nat]
  have hs2_sp : s2.sp = e.state.sp := by
    rw [hs2_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg, Arm64.State.writeReg64, hs1_sp]
  have hs2_x1 : s2.readReg64 (.gpr 1#5) = BitVec.ofNat 64 a.out := by
    rw [hs2_def]; dsimp only [Arm64.State.advancePC, Arm64.State.writeReg]
    change (s1.writeReg64 (.gpr 2#5) _).readReg64 (.gpr 1#5) = _
    rw [readReg64_writeReg64_ne _ _ _ _ (by decide), hs1_x1]
  have hs2_x2 : s2.readReg64 (.gpr 2#5) = BitVec.ofNat 64 (ref a.preset (u64At m a.slot)) := by
    rw [hs2_def]; dsimp only [Arm64.State.advancePC, Arm64.State.writeReg]
    change (s1.writeReg64 (.gpr 2#5) _).readReg64 (.gpr 2#5) = _
    rw [readReg64_writeReg64_eq _ _ _ (by decide)]
    have hev : evalBitfield .W64 .UBFM (s1.readReg .W64 (.gpr 2#5)) (s1.readReg .W64 (.gpr 2#5))
        (if a.preset = .mainnet then 5 else 3) 63 =
        s1.readReg64 (.gpr 2#5) >>> (if a.preset = .mainnet then 5 else 3) := by
      cases a.preset <;> simp [evalBitfield, Arm64.State.readReg, Arm64.State.readReg64, show (Arm64.BitfieldOp.UBFM == Arm64.BitfieldOp.UBFM) = true from rfl]
    have hshift_eq : (if a.preset = .mainnet then 5 else 3) = log2SlotsPerEpoch a.preset := by
      cases a.preset <;> rfl
    rw [hev, hs1_x2]
    apply BitVec.eq_of_toNat_eq
    have hslot_val : (e.state.mem.read64 (BitVec.ofNat 64 a.slot)).toNat = u64At m a.slot := by
      rw [show (BitVec.ofNat 64 a.slot) = addr a.slot from rfl, readLE_read64 e.state.mem a.slot hfitSlot]
      have hmem : (fun p => e.state.mem.read8 p) = m := funext hadm.memory
      rw [hmem]
    rw [BitVec.toNat_ushiftRight, hslot_val, hshift_eq,
      ← ref_eq_shift a.preset (u64At m a.slot) (u64At_lt m a.slot),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (ref_lt a.preset (u64At m a.slot) (u64At_lt m a.slot))]
  have hs2_keep : ∀ k < 32, k ≠ 2 → s2.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
    intro k hk hne2
    rw [hs2_def]; dsimp only [Arm64.State.advancePC, Arm64.State.writeReg, argReg]
    change (s1.writeReg64 (.gpr 2#5) _).readReg64 (.gpr (BitVec.ofNat 5 k)) = _
    rw [readReg64_writeReg64_ne _ _ _ _ (gpr_nat_ne k 2 hk (by omega) hne2)]
    exact hs1_keep k hk hne2
  -- Step 2: str x2, [x1]
  have hf2 : e.prog.fetchMem s2.mem s2.pc = some inst2 := by
    rw [hs2_pc, hs2_mem, codeLoaded_fetchMem hadm.loaded himg (by omega), decode_presetWord _ _ (by omega)]; rfl
  have hcanW : s2.mem.canWrite (BitVec.ofNat 64 a.out) 8 = true := by
    rw [hs2_mem]
    apply canWrite_8_of_bytes
    intro k hk
    refine (hadm.writePerm _ ?_).2
    show Within a.out 8 (BitVec.ofNat 64 a.out + BitVec.ofNat 64 k)
    unfold Within
    have ha : a.out + 8 ≤ 2 ^ 64 := hfitOut
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : a.out < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : a.out + k < 2 ^ 64)]
    omega
  have hcanW' : e.state.mem.canWrite (BitVec.ofNat 64 a.out) 8 = true := hs2_mem ▸ hcanW
  let s3 := e.prog.evalInst inst2 s2
  have hs3_def : s3 =
      ((s2.setMem (e.state.mem.write64 (BitVec.ofNat 64 a.out)
        (BitVec.ofNat 64 (ref a.preset (u64At m a.slot))))).advancePC) := by
    dsimp only [s3, Arm64.Program.evalInst, inst2]
    simp [Arm64.execInstWithSvc, execStr, checkAddrSPAligned, checkRegSPAligned, Arm64.AddrMode.baseReg,
      evalAddrMode, hs2_x1, hs2_x2, hcanW', hs2_mem, Arm64.Memory.writeSized]
  have hs3_run : s3.status = .Running := by
    rw [hs3_def]; simp [Arm64.State.advancePC, Arm64.State.setMem, hs2_run]
  have hs3_mem : s3.mem = e.state.mem.write64 (BitVec.ofNat 64 a.out)
      (BitVec.ofNat 64 (ref a.preset (u64At m a.slot))) := by
    rw [hs3_def]; simp [Arm64.State.advancePC, Arm64.State.setMem]
  have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (4 * 3) := by
    rw [hs3_def, Arm64.State.advancePC, Arm64.State.setMem]
    dsimp only; rw [hs2_pc, bitvec_add_assoc_nat]
  have hs3_sp : s3.sp = e.state.sp := by
    rw [hs3_def]; simp [Arm64.State.advancePC, Arm64.State.setMem, hs2_sp]
  have hs3_keep : ∀ k < 32, k ≠ 2 → s3.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
    intro k hk hne2
    rw [hs3_def]; simp [Arm64.State.advancePC, Arm64.State.setMem, argReg]
    exact hs2_keep k hk hne2
  have hs3_loaded : e.prog.CodeLoaded s3.mem := by
    rw [hs3_mem]
    exact codeLoaded_write64_outside hadm.loaded himg.1 (by rw [htb, hcode_len])
      a.out _ hfitOut (fun p hp => hadm.dataApart p hp)
  -- Step 3: mov x0, #0
  have hf3 : e.prog.fetchMem s3.mem s3.pc = some inst3 := by
    rw [hs3_pc, codeLoaded_fetchMem hs3_loaded himg (by omega), decode_presetWord _ _ (by omega)]; rfl
  let s4 := e.prog.evalInst inst3 s3
  have hs4_def : s4 = (s3.writeReg .W64 (.gpr 0#5) 0#64).advancePC := by
    dsimp only [s4, Arm64.Program.evalInst, inst3]
    simp [Arm64.execInstWithSvc, execMoveWide]
  have hs4_run : s4.status = .Running := by
    rw [hs4_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg, Arm64.State.writeReg64, hs3_run]
  have hs4_mem : s4.mem = s3.mem := by
    rw [hs4_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg, Arm64.State.writeReg64]
  have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (4 * 4) := by
    rw [hs4_def, Arm64.State.advancePC, Arm64.State.writeReg, Arm64.State.writeReg64]
    dsimp only; rw [hs3_pc, bitvec_add_assoc_nat]
  have hs4_sp : s4.sp = e.state.sp := by
    rw [hs4_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg, Arm64.State.writeReg64, hs3_sp]
  have hs4_x0 : s4.readReg64 (.gpr 0#5) = 0#64 := by
    rw [hs4_def]; dsimp only [Arm64.State.advancePC, Arm64.State.writeReg]
    exact readReg64_writeReg64_eq _ _ _ (by decide)
  have hs4_keep : ∀ k < 32, k ≠ 2 → k ≠ 0 → s4.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
    intro k hk hne2 hne0
    rw [hs4_def]; dsimp only [Arm64.State.advancePC, Arm64.State.writeReg, argReg]
    change (s3.writeReg64 (.gpr 0#5) 0#64).readReg64 (.gpr (BitVec.ofNat 5 k)) = _
    rw [readReg64_writeReg64_ne _ _ _ _ (gpr_nat_ne k 0 hk (by omega) hne0)]
    exact hs3_keep k hk hne2
  -- Step 4: ret x30
  have hs4_loaded : e.prog.CodeLoaded s4.mem := hs4_mem ▸ hs3_loaded
  have hf4 : e.prog.fetchMem s4.mem s4.pc = some inst4 := by
    rw [hs4_pc, codeLoaded_fetchMem hs4_loaded himg (by omega), decode_presetWord _ _ (by omega)]; rfl
  let s5 := e.prog.evalInst inst4 s4
  have hs5_def : s5 = s4.setPC (s4.readReg64 (.gpr 30#5)) := by
    dsimp only [s5, Arm64.Program.evalInst, inst4]
    simp [Arm64.execInstWithSvc]
  have hs5_run : s5.status = .Running := by
    rw [hs5_def]; simp [Arm64.State.setPC, hs4_run]
  have hs5_mem : s5.mem = e.state.mem.write64 (BitVec.ofNat 64 a.out)
      (BitVec.ofNat 64 (ref a.preset (u64At m a.slot))) := by
    rw [hs5_def]; simp [Arm64.State.setPC, hs4_mem, hs3_mem]
  have hs5_pc : s5.pc = ret e := by
    rw [hs5_def]; simp only [Arm64.State.setPC, ret, argReg]
    exact hs4_keep 30 (by omega) (by omega) (by omega)
  have hs5_sp : s5.sp = e.state.sp := by
    rw [hs5_def]; simp [Arm64.State.setPC, hs4_sp]
  have hs5_x0 : s5.readReg64 (argReg 0) = 0#64 := by
    rw [hs5_def]; simp only [Arm64.State.setPC, argReg]; simpa [Arm64.State.readReg64] using hs4_x0
  have hs5_saved : ∀ k, 19 ≤ k → k ≤ 29 → s5.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
    intro k hk1 hk2
    rw [hs5_def]; simp only [Arm64.State.setPC, Arm64.State.readReg64]
    exact hs4_keep k (by omega) (by omega) (by omega)
  have hs5_x18 : s5.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) := by
    rw [hs5_def]; simp only [Arm64.State.setPC, Arm64.State.readReg64]
    exact hs4_keep 18 (by omega) (by omega) (by omega)
  have hwalk : DWalk e.prog e.mkEvent 0 e.state s5
      [e.mkEvent inst0 e.state, e.mkEvent (inst1 a.preset) s1, e.mkEvent inst2 s2,
       e.mkEvent inst3 s3, e.mkEvent inst4 s4] :=
    .step hadm.running hf0 (by simp [inst0, isReturn])
      (.step hs1_run hf1 (by simp [inst1, isReturn])
        (.step hs2_run hf2 (by simp [inst2, isReturn])
          (.step hs3_run hf3 (by simp [inst3, isReturn])
            (.last hs4_run hf4 (by simp [inst4, isReturn]) hs5_run))))
  exact ⟨s1, s2, s3, s4, s5, rfl, rfl, rfl, rfl, rfl, hwalk, hmk, htb, heo,
    hs1_sp, hs2_sp, hs3_sp, hs4_sp, hs5_sp, hs2_x1, hs5_mem, hs5_pc, hs5_saved, hs5_x18, hs5_x0⟩

/-! ## Main `equal`, `publicTrace`, and `nonVacuity` theorems -/

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro (e : Env) m a ent adm
  obtain ⟨s1, s2, s3, s4, s5, hs1, hs2, hs3, hs4, hs5, hwalk, hmk, _, _,
    hs1_sp, hs2_sp, hs3_sp, hs4_sp, hs5_sp, hs2_x1, hs5_mem, hs5_pc, hs5_saved, hs5_x18, hs5_x0⟩ :=
    exec_run ent adm
  obtain ⟨⟨_, hadm⟩, _⟩ := adm
  have hfitSlot : Fits a.slot 8 := ent.2.2.1
  have hfitOut : Fits a.out 8 := ent.2.2.2.1
  have hx0 : e.state.readReg64 (.gpr 0#5) = BitVec.ofNat 64 a.slot := by
    simpa [argReg, argList] using hadm.argRegs 0 (by simp [argList])
  let evs := [e.mkEvent inst0 e.state, e.mkEvent (inst1 a.preset) s1, e.mkEvent inst2 s2,
              e.mkEvent inst3 s3, e.mkEvent inst4 s4]
  refine ⟨⟨s5, project e s5 evs, ⟨evs, hwalk, rfl⟩⟩, ?_⟩
  intro (f : Arm64.State) run hexec
  rcases hexec with ⟨evs', hevs', rfl⟩
  obtain ⟨rfl, rfl⟩ := DWalk.unique hevs' hwalk
  have hev0 : e.mkEvent inst0 e.state =
      Event.mk e.state.pc e.state.sp [⟨false, BitVec.ofNat 64 a.slot, 8⟩] none := by
    rw [hmk]; simp [mkEv, inst0, Lantern.Models.ARM64.dataAccesses, evalAddrMode, hx0, Arm64.MemWidth.bytes, callTarget]
  have hev1 : e.mkEvent (inst1 a.preset) s1 =
      Event.mk s1.pc e.state.sp [] none := by
    rw [hmk]; simp [mkEv, inst1, Lantern.Models.ARM64.dataAccesses, callTarget, hs1_sp]
  have hev2 : e.mkEvent inst2 s2 =
      Event.mk s2.pc e.state.sp [⟨true, BitVec.ofNat 64 a.out, 8⟩] none := by
    rw [hmk]; simp [mkEv, inst2, Lantern.Models.ARM64.dataAccesses, evalAddrMode, hs2_x1, Arm64.MemWidth.bytes, callTarget, hs2_sp]
  have hev3 : e.mkEvent inst3 s3 =
      Event.mk s3.pc e.state.sp [] none := by
    rw [hmk]; simp [mkEv, inst3, Lantern.Models.ARM64.dataAccesses, callTarget, hs3_sp]
  have hev4 : e.mkEvent inst4 s4 =
      Event.mk s4.pc e.state.sp [] none := by
    rw [hmk]; simp [mkEv, inst4, Lantern.Models.ARM64.dataAccesses, callTarget, hs4_sp]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · -- 1. result
    simp only [project, hs5_x0]
    refine ⟨rfl, ref_lt a.preset (u64At m a.slot) (u64At_lt m a.slot), ?_⟩
    rw [hs5_mem]
    have h := readLE_write64 e.state.mem a.out (BitVec.ofNat 64 (ref a.preset (u64At m a.slot))) hfitOut
    simpa [addr, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (ref_lt a.preset (u64At m a.slot) (u64At_lt m a.slot))] using h
  · -- 2. writes
    intro p hp
    have hdb : dataBytes e true evs =
        (DataAccess.addresses ⟨true, BitVec.ofNat 64 a.out, 8⟩).filter
          (fun p => !decide (stack e p) && !decide (image e p)) := by
      simp [dataBytes, evs, hev0, hev1, hev2, hev3, hev4]
    change p ∈ dataBytes e true evs at hp
    rw [hdb] at hp
    simp only [DataAccess.addresses, List.mem_filter, List.mem_map, List.mem_range,
      Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hp
    rcases hp with ⟨⟨j, hj, rfl⟩, _, _⟩
    have haOut : a.out + 8 ≤ 2 ^ 64 := hfitOut
    left
    show Within a.out 8 (BitVec.ofNat 64 a.out + BitVec.ofNat 64 j)
    unfold Within
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : a.out < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega)]
    omega
  · -- 3. reads
    intro p hp
    have hdb : dataBytes e false evs =
        (DataAccess.addresses ⟨false, BitVec.ofNat 64 a.slot, 8⟩).filter
          (fun p => !decide (stack e p) && !decide (image e p)) := by
      simp [dataBytes, evs, hev0, hev1, hev2, hev3, hev4]
    change p ∈ dataBytes e false evs at hp
    rw [hdb] at hp
    simp only [DataAccess.addresses, List.mem_filter, List.mem_map, List.mem_range,
      Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hp
    rcases hp with ⟨⟨j, hj, rfl⟩, _, _⟩
    have haSlot : a.slot + 8 ≤ 2 ^ 64 := hfitSlot
    left
    show Within a.slot 8 (BitVec.ofNat 64 a.slot + BitVec.ofNat 64 j)
    unfold Within
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : a.slot < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega)]
    omega
  · -- 4. unchanged
    intro p hnw _ _
    show f.mem.read8 p = m p
    rw [hs5_mem, show BitVec.ofNat 64 a.out = addr a.out from rfl,
      read8_write64_outside _ _ _ _ hfitOut hnw]
    exact hadm.memory p
  · -- 5. rollback
    intro hne
    exfalso
    apply hne
    simp [project, hs5_x0]
  · -- 6. noFailedEffects
    intro _
    rfl
  · -- 7. calls
    intro c hc
    simp only [project, calls, hev0, hev1, hev2, hev3, hev4, List.filterMap] at hc
    cases hc
  · -- 8. stack
    show stackUse e evs ≤ 0
    simp only [stackUse, evs, hev0, hev1, hev2, hev3, hev4, List.map_cons, List.map_nil,
      List.foldl_cons, List.foldl_nil, BitVec.sub_self, BitVec.toNat_zero]
    decide
  · -- 9. steps
    show evs.length ≤ 5
    simp [evs]
  · -- 10. effects
    rfl
  · -- 11. Returned
    exact ⟨hs5_pc, hs5_sp, hs5_saved, hs5_x18⟩

theorem publicTrace : spec.PublicTrace machine := by
  intro (e1 : Env) (e2 : Env) m1 m2 a (f1 : Arm64.State) (f2 : Arm64.State) r1 r2 ent1 ent2 adm1 adm2 hpub _ hexec1 hexec2
  obtain ⟨s11, s12, s13, s14, s15, _, _, _, _, _, hwalk1, hmk1, _, _,
    hs11_sp, hs12_sp, hs13_sp, hs14_sp, _, hs12_x1, _, _, _, _, _⟩ := exec_run ent1 adm1
  obtain ⟨s21, s22, s23, s24, s25, _, _, _, _, _, hwalk2, hmk2, _, _,
    hs21_sp, hs22_sp, hs23_sp, hs24_sp, _, hs22_x1, _, _, _, _, _⟩ := exec_run ent2 adm2
  rcases hexec1 with ⟨evs1, hevs1, rfl⟩
  rcases hexec2 with ⟨evs2, hevs2, rfl⟩
  obtain ⟨rfl, rfl⟩ := DWalk.unique hevs1 hwalk1
  obtain ⟨rfl, rfl⟩ := DWalk.unique hevs2 hwalk2
  obtain ⟨⟨_, hadm1⟩, _⟩ := adm1
  obtain ⟨⟨_, hadm2⟩, _⟩ := adm2
  rcases hpub with ⟨hbase, htb, _, hsb, _, hsp, _⟩
  have hx0_1 : e1.state.readReg64 (.gpr 0#5) = BitVec.ofNat 64 a.slot := by
    simpa [argReg, argList] using hadm1.argRegs 0 (by simp [argList])
  have hx0_2 : e2.state.readReg64 (.gpr 0#5) = BitVec.ofNat 64 a.slot := by
    simpa [argReg, argList] using hadm2.argRegs 0 (by simp [argList])
  have hpred_eq : (fun p => !decide (stack e1 p) && !decide (image e1 p)) =
      (fun p => !decide (stack e2 p) && !decide (image e2 p)) := by
    funext p
    simp [stack, image, hsp, hsb, hbase, htb]
  have hacc_eq : ∀ b,
      ((([e1.mkEvent inst0 e1.state, e1.mkEvent (inst1 a.preset) s11, e1.mkEvent inst2 s12,
          e1.mkEvent inst3 s13, e1.mkEvent inst4 s14].flatMap Event.accesses).filter
            fun x => x.write == b).flatMap Lantern.Models.ARM64.DataAccess.addresses) =
      ((([e2.mkEvent inst0 e2.state, e2.mkEvent (inst1 a.preset) s21, e2.mkEvent inst2 s22,
          e2.mkEvent inst3 s23, e2.mkEvent inst4 s24].flatMap Event.accesses).filter
            fun x => x.write == b).flatMap Lantern.Models.ARM64.DataAccess.addresses) := by
    intro b
    rw [hmk1, hmk2]
    simp [mkEv, inst0, inst1, inst2, inst3, inst4, Lantern.Models.ARM64.dataAccesses,
      evalAddrMode, hx0_1, hx0_2, hs12_x1, hs22_x1]
  have hev_calls : ∀ (e' : Env) (s1' s2' s3' s4' : Arm64.State),
      e'.mkEvent = mkEv →
      calls e' [e'.mkEvent inst0 e'.state, e'.mkEvent (inst1 a.preset) s1', e'.mkEvent inst2 s2',
        e'.mkEvent inst3 s3', e'.mkEvent inst4 s4'] = [] := by
    intro e' s1' s2' s3' s4' hmk'
    rw [hmk']
    simp [mkEv, calls, callTarget, inst0, inst1, inst2, inst3, inst4]
  have hstk_zero : ∀ (e' : Env) (s1' s2' s3' s4' : Arm64.State),
      e'.mkEvent = mkEv →
      s1'.sp = e'.state.sp → s2'.sp = e'.state.sp → s3'.sp = e'.state.sp → s4'.sp = e'.state.sp →
      stackUse e' [e'.mkEvent inst0 e'.state, e'.mkEvent (inst1 a.preset) s1', e'.mkEvent inst2 s2',
        e'.mkEvent inst3 s3', e'.mkEvent inst4 s4'] = 0 := by
    intro e' s1' s2' s3' s4' hmk' h1 h2 h3 h4
    rw [hmk']
    simp only [stackUse, mkEv, h1, h2, h3, h4, List.map_cons, List.map_nil,
      List.foldl_cons, List.foldl_nil, BitVec.sub_self, BitVec.toNat_zero]
    rfl
  refine ⟨?_, ?_, ?_, ?_, rfl⟩
  · simp only [project, dataBytes, hacc_eq false, hpred_eq]
  · simp only [project, dataBytes, hacc_eq true, hpred_eq]
  · simp only [project, hev_calls e1 s11 s12 s13 s14 hmk1, hev_calls e2 s21 s22 s23 s24 hmk2]
  · rw [project, hstk_zero e1 s11 s12 s13 s14 hmk1 hs11_sp hs12_sp hs13_sp hs14_sp,
      project, hstk_zero e2 s21 s22 s23 s24 hmk2 hs21_sp hs22_sp hs23_sp hs24_sp]

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let a0 : Args := ⟨.mainnet, 0x20000, 0x30000⟩
  let base0 : BitVec 64 := 0x10000#64
  let sp0 : BitVec 64 := 0x40000#64
  let lr0 : BitVec 64 := 0x50000#64
  let prog0 : Arm64.Program := Arm64.Program.ofWords base0 words0.toList
  let mem0 : Arm64.Memory :=
    Arm64.Memory.ofFn
      (fun p => if (p - base0).toNat < 20 then prog0.code[(p - base0).toNat]! else 0#8)
      (fun p =>
        if (p - base0).toNat < 20 then some Arm64.Perm.rx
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
      textBytes := 20
      calleeName := fun _ => "?"
      mkEvent := mkEv
      stackBytes := 0
      entryOffset := 0 }
  let m0 : Lantern.Reference.Memory := fun p => mem0.read8 p
  refine ⟨e0, m0, a0, ?_, ?_⟩
  · refine ⟨by decide, by decide, by unfold Fits; decide, by unfold Fits; decide, ?_⟩
    left; decide
  · have hcode_len : prog0.code.length = 20 := by decide
    have hloaded : prog0.CodeLoaded mem0 := by
      unfold Arm64.Program.CodeLoaded
      refine ⟨by decide, by rw [hcode_len]; decide, fun i hi => ?_⟩
      have hi20 : i < 20 := by rw [← hcode_len]; exact hi
      have hbase_eq : prog0.base = base0 := rfl
      have hsub : (prog0.base + BitVec.ofNat 64 i - base0).toNat = i := by
        rw [hbase_eq, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : i < 2 ^ 64)]
      simp only [mem0, Arm64.Memory.ofFn, Arm64.Memory.read8, Arm64.Memory.perm,
        Arm64.Memory.isLazyFree, hsub, hi20, ↓reduceIte]
      refine ⟨?_, rfl, rfl⟩
      rw [getElem!_pos]
    have hv0 : ⟨none, .mainnet, some .phase0, 0⟩ ∈ variants := by decide
    have himg0 : HasImage e0 ⟨none, .mainnet, some .phase0, 0⟩ :=
      ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl, rfl⟩
    have hreadP : ∀ p, spec.readable m0 a0 p → mem0.canRead p 1 = true := by
      intro p hp
      change 0x20000 ≤ p.toNat ∧ p.toNat < 0x20000 + 8 at hp
      have hsub1 : ¬(p - base0).toNat < 20 := by
        have hle : base0 ≤ p := by simpa [BitVec.le_def, base0] using (by omega : 0x10000 ≤ p.toNat)
        rw [BitVec.toNat_sub_of_le hle]; change ¬(p.toNat - 0x10000 < 20); omega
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
      have hsub1 : ¬(p - base0).toNat < 20 := by
        have hle : base0 ≤ p := by simpa [BitVec.le_def, base0] using (by omega : 0x10000 ≤ p.toNat)
        rw [BitVec.toNat_sub_of_le hle]; change ¬(p.toNat - 0x10000 < 20); omega
      have hsub2 : ¬(p - 0x20000#64).toNat < 8 := by
        have hle : 0x20000#64 ≤ p := by simpa [BitVec.le_def] using (by omega : 0x20000 ≤ p.toNat)
        rw [BitVec.toNat_sub_of_le hle]; change ¬(p.toNat - 0x20000 < 8); omega
      have hsub3 : (p - 0x30000#64).toNat < 8 := by
        have hle : 0x30000#64 ≤ p := by simpa [BitVec.le_def] using hp.1
        rw [BitVec.toNat_sub_of_le hle]; change p.toNat - 0x30000 < 8; omega
      simp only [mem0, Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm,
        Arm64.Memory.allNoLazyFree, Arm64.Memory.ofFn, Arm64.Memory.perm, Arm64.Memory.isLazyFree, Bool.and_true]
      rw [ite_eq_right_of_eq_false _ _ (eq_false hsub1), ite_eq_right_of_eq_false _ _ (eq_false hsub2), ite_eq_left_of_eq_true _ _ (eq_true hsub3)]
      simp [Arm64.Perm.rw, Arm64.Perm.rwx]
    have hda : ∀ p, spec.writable m0 a0 p → ¬image e0 p := by
      intro p hw hc
      change 0x30000 ≤ p.toNat ∧ p.toNat < 0x30000 + 8 at hw
      unfold image Within at hc
      dsimp only [e0, base0] at hc
      change 0x10000 ≤ p.toNat ∧ p.toNat < 0x10000 + 20 at hc
      omega
    refine ⟨⟨⟨⟨none, .mainnet, some .phase0, 0⟩, hv0, himg0⟩, ?_⟩,
      ⟨⟨none, .mainnet, some .phase0, 0⟩, hv0, rfl, himg0⟩⟩
    exact
      { loaded := hloaded
        placed := by dsimp only [e0, base0]; decide
        running := rfl
        pc := rfl
        memory := fun _ => rfl
        argCount := by decide
        argRegs := fun i hi => by
          have hi2 : i < 2 := hi
          rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
            simp [e0, st0, regs0, argList, a0, argReg, Arm64.State.readReg64,
              Arm64.RegFile.write, Arm64.RegFile.read]
        argFit := fun x hx => by simp [argList, a0] at hx; rcases hx with rfl | rfl <;> decide
        spAligned := by decide
        stackBytes := rfl
        stackRoom := by decide
        stackApart := fun p hp => by
          dsimp only [stack, e0, st0, sp0] at hp
          omega
        dataApart := hda
        stackPerm := fun p hp => by
          dsimp only [stack, e0, st0, sp0] at hp
          omega
        readPerm := hreadP
        writePerm := hwriteP }

end Lantern.ARM64.lantern_compute_epoch_at_slot
