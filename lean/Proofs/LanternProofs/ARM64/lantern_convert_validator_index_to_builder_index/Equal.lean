import LanternReference.ConvertValidatorIndexToBuilderIndex
import LanternModels.ARM64.lantern_convert_validator_index_to_builder_indexImage
import LanternProofs.ARM64.Contract
import LanternProofs.ARM64.Helpers

/-!
Formal verification of `lantern_convert_validator_index_to_builder_index` on ARM64
(`Armv8.0-A`, AAPCS64), covering all 7 guarantee groups of `ARCHITECTURE.md` section 8.
-/
namespace Lantern.Proofs.ARM64.lantern_convert_validator_index_to_builder_index

open Arm64
open Lantern.Models.ARM64
open Lantern.Models.ARM64.lantern_convert_validator_index_to_builder_index
open Lantern.Reference
open Lantern.Reference.ConvertValidatorIndexToBuilderIndex
open Lantern.Contract
open Lantern.Proofs.ARM64.Contract
open Lantern.Proofs.ARM64.Helpers

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 5

def mkEv (i : Arm64.Instr) (s : Arm64.State) : Event :=
  { pc := s.pc
    low := s.sp
    accesses := dataAccesses i s
    target := if isCall i then some s.pc else none }

def fixEnv (e : Contract.Env) : Prop :=
  e.prog = Arm64.Program.ofWords e.base words0.toList ∧
  e.textBytes = bytes0.size ∧
  e.entryOffset = 0 ∧
  e.mkEvent = mkEv

def machine : Lantern.Contract.Machine Args :=
  Lantern.Proofs.ARM64.Contract.machine spec argsList fixEnv

/-! ## Concrete instructions & decodes -/

private def i0 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 9#5) (.Offset (.gpr 0#5) 0#64)
private def i1 : Arm64.Instr := .logicalImm .W64 .AND (.gpr 9#5) (.gpr 9#5) 0xfffffeffffffffff#64
private def i2 : Arm64.Instr := .str .X64 (.gpr 9#5) (.Offset (.gpr 1#5) 0#64)
private def i3 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0
private def i4 : Arm64.Instr := .ret (.gpr 30#5)

private theorem dec0 : Arm64.decode words0[0] = some i0 := by decide
private theorem dec1 : Arm64.decode words0[1] = some i1 := by decide
private theorem dec2 : Arm64.decode words0[2] = some i2 := by decide
private theorem dec3 : Arm64.decode words0[3] = some i3 := by decide
private theorem dec4 : Arm64.decode words0[4] = some i4 := by decide

/-! ## Memory, permission, and arithmetic helpers -/

private theorem addr_add_nat (a : Nat) (k : Nat) (hfit : a + k < 2 ^ 64) :
    addr a + BitVec.ofNat 64 k = addr (a + k) := by
  apply BitVec.eq_of_toNat_eq
  simp [addr, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : a < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
    Nat.mod_eq_of_lt hfit]

private theorem canRead_of_pointwise (mem : Arm64.Memory) (a : BitVec 64) (n : Nat)
    (h : ∀ j < n, mem.canRead (a + BitVec.ofNat 64 j) 1 = true) :
    mem.canRead a n = true := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    have h0 := h 0 (Nat.zero_lt_succ n)
    simp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
      Bool.and_true, BitVec.add_zero, Bool.and_eq_true] at h0
    have htail : mem.canRead (a + 1#64) n = true := by
      apply ih
      intro j hj
      have hj' := h (j + 1) (Nat.succ_lt_succ hj)
      have hadd : a + 1#64 + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (j + 1) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm 1 j]
      rw [hadd]
      exact hj'
    simp only [Arm64.Memory.canRead, Bool.and_eq_true] at htail
    simp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
      Bool.and_eq_true]
    exact ⟨⟨h0.1, htail.1⟩, ⟨h0.2, htail.2⟩⟩

private theorem canWrite_of_pointwise (mem : Arm64.Memory) (a : BitVec 64) (n : Nat)
    (h : ∀ j < n, mem.canWrite (a + BitVec.ofNat 64 j) 1 = true) :
    mem.canWrite a n = true := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    have h0 := h 0 (Nat.zero_lt_succ n)
    simp only [Arm64.Memory.canWrite, Arm64.Memory.allPerm, Bool.and_true, BitVec.add_zero,
      Bool.and_eq_true] at h0
    have htail : mem.canWrite (a + 1#64) n = true := by
      apply ih
      intro j hj
      have hj' := h (j + 1) (Nat.succ_lt_succ hj)
      have hadd : a + 1#64 + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (j + 1) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm 1 j]
      rw [hadd]
      exact hj'
    simp only [Arm64.Memory.canWrite, Arm64.Memory.allPerm, Bool.and_eq_true] at htail ⊢
    exact ⟨h0, htail⟩

private theorem read64_eq_u64At (mem : Arm64.Memory) (a : Nat) (hfit : Fits a 8) :
    (mem.read64 (addr a)).toNat = u64At (fun p => mem.read8 p) a := by
  have h1 : ∀ k < 8, addr a + BitVec.ofNat 64 k = addr (a + k) := fun k _ =>
    addr_add_nat a k (by unfold Fits at hfit; omega)
  simp only [Arm64.Memory.read64,
    h1 0 (by omega), h1 1 (by omega), h1 2 (by omega), h1 3 (by omega),
    h1 4 (by omega), h1 5 (by omega), h1 6 (by omega), h1 7 (by omega)]
  have hb : ∀ k, (mem.read8 (addr (a + k))).toNat < 256 := fun k => (mem.read8 _).isLt
  have hor : ∀ x y : Nat, y < 256 → (x <<< 8) ||| y = 256 * x + y := by
    intro x y hy
    rw [Nat.shiftLeft_eq, show x * 2 ^ 8 = 256 * x by omega]
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_or]
    by_cases hk : k < 8
    · have h256 : (256 : Nat) = 2 ^ (8 - k) * 2 ^ k := by
        rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
      have h256x : 256 * x = (2 ^ (8 - k) * x) * 2 ^ k := by
        rw [h256]; exact Nat.mul_right_comm _ _ _
      have heq8k : 8 - k = (8 - k - 1) + 1 := by omega
      have hpow : 2 ^ (8 - k) = 2 * 2 ^ (8 - k - 1) := by
        calc 2 ^ (8 - k) = 2 ^ ((8 - k - 1) + 1) := congrArg (2 ^ ·) heq8k
          _ = 2 ^ (8 - k - 1) * 2 := Nat.pow_succ _ _
          _ = 2 * 2 ^ (8 - k - 1) := Nat.mul_comm _ _
      have h0 : (256 * x).testBit k = false := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, h256x,
          Nat.mul_div_cancel _ (Nat.pow_pos (by decide)), hpow, Nat.mul_assoc]
        simp [Nat.mul_mod_right]
      have h1' : (256 * x + y).testBit k = y.testBit k := by
        rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
        have hadd : 256 * x + y = y + (2 * (2 ^ (8 - k - 1) * x)) * 2 ^ k := by
          calc 256 * x + y = y + 256 * x := Nat.add_comm _ _
            _ = y + (2 ^ (8 - k) * x) * 2 ^ k := by rw [h256x]
            _ = y + ((2 * 2 ^ (8 - k - 1)) * x) * 2 ^ k := by rw [hpow]
            _ = y + (2 * (2 ^ (8 - k - 1) * x)) * 2 ^ k := by rw [Nat.mul_assoc 2 _ x]
        rw [hadd, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide))]
        simp [Nat.add_mul_mod_self_left]
      rw [h0, h1', Bool.false_or]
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
          have hdm := (Nat.div_add_mod x (2 ^ (k - 8))).symm
          calc 256 * x = 2 ^ 8 * x := rfl
            _ = 2 ^ 8 * (2 ^ (k - 8) * (x / 2 ^ (k - 8)) + x % 2 ^ (k - 8)) := by rw [← hdm]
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
        rw [hxy, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt hsum,
          Nat.zero_add, hdiv0]
      have h1' : (256 * x + y).testBit k = (256 * x).testBit k := by
        rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, hd]
      rw [hyk, Bool.or_false, h1']
  have hb0 := hb 0; have hb1 := hb 1; have hb2 := hb 2; have hb3 := hb 3
  have hb4 := hb 4; have hb5 := hb 5; have hb6 := hb 6; have hb7 := hb 7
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
    hor _ _ hb6, hor _ _ hb5, hor _ _ hb4, hor _ _ hb3,
    hor _ _ hb2, hor _ _ hb1, hor _ _ hb0]
  omega

private theorem write8_read8_eq (m : Arm64.Memory) (a : BitVec 64) (v : BitVec 8) :
    (m.write8 a v).read8 a = v := by
  simp [Arm64.Memory.write8, Arm64.Memory.read8]

private theorem write8_read8_ne (m : Arm64.Memory) (a p : BitVec 64) (v : BitVec 8) (h : p ≠ a) :
    (m.write8 a v).read8 p = m.read8 p := by
  simp [Arm64.Memory.write8, Arm64.Memory.read8, h]

private theorem write8_perm (m : Arm64.Memory) (a p : BitVec 64) (v : BitVec 8) :
    (m.write8 a v).perm p = m.perm p := by
  by_cases h : p = a
  · subst h
    unfold Arm64.Memory.write8 Arm64.Memory.perm Arm64.Memory.rawPerm
    simp only [↓reduceIte]
    cases m.cells p with
    | none => rfl
    | some cell =>
      rcases cell with ⟨op, _⟩
      cases op <;> rfl
  · simp [Arm64.Memory.write8, Arm64.Memory.perm, Arm64.Memory.rawPerm, h]

private theorem write8_isLazyFree (m : Arm64.Memory) (a p : BitVec 64) (v : BitVec 8)
    (hlf : m.isLazyFree p = false) :
    (m.write8 a v).isLazyFree p = false := by
  by_cases h : p = a
  · subst h
    unfold Arm64.Memory.isLazyFree at hlf
    unfold Arm64.Memory.write8 Arm64.Memory.isLazyFree Arm64.Memory.rawPerm
    simp only [↓reduceIte]
    cases hcell : m.cells p with
    | none => simp
    | some cell =>
      rcases cell with ⟨op, _⟩
      cases op
      · simp
      · simp only [hcell] at hlf ⊢
  · simpa [Arm64.Memory.write8, Arm64.Memory.isLazyFree, h] using hlf

private theorem write64_perm (m : Arm64.Memory) (a p : BitVec 64) (v : BitVec 64) :
    (m.write64 a v).perm p = m.perm p := by
  simp only [Arm64.Memory.write64]; repeat rw [write8_perm]

private theorem write64_isLazyFree (m : Arm64.Memory) (a p : BitVec 64) (v : BitVec 64)
    (hlf : m.isLazyFree p = false) :
    (m.write64 a v).isLazyFree p = false := by
  simp only [Arm64.Memory.write64]
  repeat (first | apply write8_isLazyFree | exact hlf)

private theorem write64_read8_at (m : Arm64.Memory) (a v : BitVec 64) (k : Nat) (hk : k < 8) :
    (m.write64 a v).read8 (a + BitVec.ofNat 64 k) = v.extractLsb' (8 * k) 8 := by
  have ne : ∀ i j : Nat, i < 8 → j < 8 → i ≠ j →
      a + BitVec.ofNat 64 i ≠ a + BitVec.ofNat 64 j := by
    intro i j hi hj hij heq
    have h1 := congrArg BitVec.toNat ((BitVec.add_right_inj a).mp heq)
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)] at h1
    exact hij h1
  simp only [Arm64.Memory.write64]
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [write8_read8_ne _ _ _ _ (ne 0 7 (by omega) (by omega) (by omega)),
      write8_read8_ne _ _ _ _ (ne 0 6 (by omega) (by omega) (by omega)),
      write8_read8_ne _ _ _ _ (ne 0 5 (by omega) (by omega) (by omega)),
      write8_read8_ne _ _ _ _ (ne 0 4 (by omega) (by omega) (by omega)),
      write8_read8_ne _ _ _ _ (ne 0 3 (by omega) (by omega) (by omega)),
      write8_read8_ne _ _ _ _ (ne 0 2 (by omega) (by omega) (by omega)),
      write8_read8_ne _ _ _ _ (ne 0 1 (by omega) (by omega) (by omega)),
      write8_read8_eq]
  · rw [write8_read8_ne _ _ _ _ (ne 1 7 (by omega) (by omega) (by omega)),
      write8_read8_ne _ _ _ _ (ne 1 6 (by omega) (by omega) (by omega)),
      write8_read8_ne _ _ _ _ (ne 1 5 (by omega) (by omega) (by omega)),
      write8_read8_ne _ _ _ _ (ne 1 4 (by omega) (by omega) (by omega)),
      write8_read8_ne _ _ _ _ (ne 1 3 (by omega) (by omega) (by omega)),
      write8_read8_ne _ _ _ _ (ne 1 2 (by omega) (by omega) (by omega)),
      write8_read8_eq]
  · rw [write8_read8_ne _ _ _ _ (ne 2 7 (by omega) (by omega) (by omega)),
      write8_read8_ne _ _ _ _ (ne 2 6 (by omega) (by omega) (by omega)),
      write8_read8_ne _ _ _ _ (ne 2 5 (by omega) (by omega) (by omega)),
      write8_read8_ne _ _ _ _ (ne 2 4 (by omega) (by omega) (by omega)),
      write8_read8_ne _ _ _ _ (ne 2 3 (by omega) (by omega) (by omega)),
      write8_read8_eq]
  · rw [write8_read8_ne _ _ _ _ (ne 3 7 (by omega) (by omega) (by omega)),
      write8_read8_ne _ _ _ _ (ne 3 6 (by omega) (by omega) (by omega)),
      write8_read8_ne _ _ _ _ (ne 3 5 (by omega) (by omega) (by omega)),
      write8_read8_ne _ _ _ _ (ne 3 4 (by omega) (by omega) (by omega)),
      write8_read8_eq]
  · rw [write8_read8_ne _ _ _ _ (ne 4 7 (by omega) (by omega) (by omega)),
      write8_read8_ne _ _ _ _ (ne 4 6 (by omega) (by omega) (by omega)),
      write8_read8_ne _ _ _ _ (ne 4 5 (by omega) (by omega) (by omega)),
      write8_read8_eq]
  · rw [write8_read8_ne _ _ _ _ (ne 5 7 (by omega) (by omega) (by omega)),
      write8_read8_ne _ _ _ _ (ne 5 6 (by omega) (by omega) (by omega)),
      write8_read8_eq]
  · rw [write8_read8_ne _ _ _ _ (ne 6 7 (by omega) (by omega) (by omega)),
      write8_read8_eq]
  · rw [write8_read8_eq]

private theorem write64_read8_outside (m : Arm64.Memory) (a : Nat) (v : BitVec 64) (p : BitVec 64)
    (hfit : Fits a 8) (hnot : ¬Within a 8 p) :
    (m.write64 (addr a) v).read8 p = m.read8 p := by
  have ha : (addr a).toNat = a := by
    simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show a < 2 ^ 64 by unfold Fits at hfit; omega)]
  have n : ∀ k < 8, p ≠ addr a + BitVec.ofNat 64 k := by
    intro k hk heq
    apply hnot
    unfold Within
    rw [heq, BitVec.toNat_add, ha, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
      Nat.mod_eq_of_lt (by unfold Fits at hfit; omega)]
    omega
  simp only [Arm64.Memory.write64]
  rw [write8_read8_ne _ _ _ _ (n 7 (by omega)),
    write8_read8_ne _ _ _ _ (n 6 (by omega)),
    write8_read8_ne _ _ _ _ (n 5 (by omega)),
    write8_read8_ne _ _ _ _ (n 4 (by omega)),
    write8_read8_ne _ _ _ _ (n 3 (by omega)),
    write8_read8_ne _ _ _ _ (n 2 (by omega)),
    write8_read8_ne _ _ _ _ (n 1 (by omega)),
    write8_read8_ne _ _ _ _ (n 0 (by omega))]

private theorem readLE_write64 (m : Arm64.Memory) (a : Nat) (v : BitVec 64) (hfit : Fits a 8) :
    u64At (fun p => (m.write64 (addr a) v).read8 p) a = v.toNat := by
  rw [← read64_eq_u64At (m.write64 (addr a) v) a hfit]
  have h64 : (m.write64 (addr a) v).read64 (addr a) = v := by
    simp only [Arm64.Memory.read64]
    rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl, write64_read8_at _ _ _ 0 (by omega),
      show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, write64_read8_at _ _ _ 1 (by omega),
      show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, write64_read8_at _ _ _ 2 (by omega),
      show (3#64 : BitVec 64) = BitVec.ofNat 64 3 from rfl, write64_read8_at _ _ _ 3 (by omega),
      show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, write64_read8_at _ _ _ 4 (by omega),
      show (5#64 : BitVec 64) = BitVec.ofNat 64 5 from rfl, write64_read8_at _ _ _ 5 (by omega),
      show (6#64 : BitVec 64) = BitVec.ofNat 64 6 from rfl, write64_read8_at _ _ _ 6 (by omega),
      show (7#64 : BitVec 64) = BitVec.ofNat 64 7 from rfl, write64_read8_at _ _ _ 7 (by omega)]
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

/-! ## Step lemmas -/

private theorem step_i0 (prog : Arm64.Program) (s : Arm64.State)
    (hcan : s.mem.canRead (s.readReg64 (.gpr 0#5)) 8 = true) :
    let s' := prog.evalInst i0 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr 9#5) = s.mem.read64 (s.readReg64 (.gpr 0#5)) ∧
    (∀ k : BitVec 5, k ≠ 9#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have h0ne : (0#5 == 31#5) = false := by decide
  have h9ne : (9#5 == 31#5) = false := by decide
  have hcan' : s.mem.canRead (s.regs.read 0#5) 8 = true := by
    simpa [Arm64.State.readReg64, h0ne] using hcan
  simp only [Arm64.Program.evalInst, i0, Arm64.execInstWithSvc, execLdr, checkAddrSPAligned,
    checkRegSPAligned, Arm64.evalAddrMode, AddrMode.baseReg, Arm64.State.readReg64,
    Arm64.MemWidth.bytes, Arm64.Memory.readSized, BitVec.add_zero, h0ne, h9ne,
    hcan', Bool.not_true, Bool.false_eq_true, ↓reduceIte, Arm64.State.writeReg,
    Arm64.State.writeReg64, Arm64.State.advancePC]
  refine ⟨trivial, trivial, trivial, trivial, ?_, fun k hk => ?_⟩
  · change (s.writeReg64 (.gpr 9#5) _).readReg64 (.gpr 9#5) = s.mem.read64 (s.regs.read 0#5)
    rw [writeReg64_readReg64_same _ _ (by decide)]
  · change (s.writeReg64 (.gpr 9#5) _).readReg64 (.gpr k) = s.readReg64 (.gpr k)
    exact writeReg64_readReg64_diff _ _ _ _ hk

private theorem step_i1 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i1 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr 9#5) = s.readReg64 (.gpr 9#5) &&& 0xfffffeffffffffff#64 ∧
    (∀ k : BitVec 5, k ≠ 9#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  simp only [Arm64.Program.evalInst, i1, Arm64.execInstWithSvc, execLogicalImm,
    evalLogical, Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.writeReg64,
    Arm64.State.advancePC, Bool.false_eq_true, ↓reduceIte]
  refine ⟨trivial, trivial, trivial, trivial, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  change (s.writeReg64 (.gpr 9#5) _).readReg64 (.gpr 9#5) = _
  rw [writeReg64_readReg64_same _ _ (by decide)]

private theorem step_i2 (prog : Arm64.Program) (s : Arm64.State)
    (hcan : s.mem.canWrite (s.readReg64 (.gpr 1#5)) 8 = true) :
    let s' := prog.evalInst i2 s
    s'.pc = s.pc + 4#64 ∧
    s'.mem = s.mem.write64 (s.readReg64 (.gpr 1#5)) (s.readReg64 (.gpr 9#5)) ∧
    s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have h1ne : (1#5 == 31#5) = false := by decide
  have h9ne : (9#5 == 31#5) = false := by decide
  have hcan' : s.mem.canWrite (s.regs.read 1#5) 8 = true := by
    simpa [Arm64.State.readReg64, h1ne] using hcan
  simp only [Arm64.Program.evalInst, i2, Arm64.execInstWithSvc, execStr, checkAddrSPAligned,
    checkRegSPAligned, Arm64.evalAddrMode, AddrMode.baseReg, Arm64.State.readReg64,
    Arm64.MemWidth.bytes, Arm64.Memory.writeSized, BitVec.add_zero, h1ne, h9ne,
    hcan', Bool.not_true, Bool.false_eq_true, ↓reduceIte, Arm64.State.setMem,
    Arm64.State.advancePC]
  exact ⟨trivial, trivial, trivial, trivial, fun _ => trivial⟩

private theorem step_i3 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i3 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr 0#5) = 0#64 ∧
    (∀ k : BitVec 5, k ≠ 0#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  simp only [Arm64.Program.evalInst, i3, Arm64.execInstWithSvc, execMoveWide,
    Arm64.State.writeReg, Arm64.State.advancePC]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  change (s.writeReg64 (.gpr 0#5) 0#64).readReg64 (.gpr 0#5) = 0#64
  exact writeReg64_readReg64_same _ _ (by decide) _

private theorem step_i4 (prog : Arm64.Program) (s : Arm64.State) (target : BitVec 64)
    (hx30 : s.readReg64 (.gpr 30#5) = target) :
    let s' := prog.evalInst i4 s
    s'.pc = target ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  simp only [Arm64.Program.evalInst, i4, Arm64.execInstWithSvc, hx30, Arm64.State.setPC]
  exact ⟨trivial, trivial, trivial, trivial, fun _ => rfl⟩

/-! ## Execution evaluation -/

private theorem eval_fn (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hentry : spec.entry m a) (hfix : fixEnv e)
    (hadm : Contract.Admissible (argsList a) (spec.stackBound .arm64 m a)
      (spec.readable m a) (spec.writable m a) e m) :
    ∃ f evs,
      DWalk e.prog e.mkEvent 0 e.state f evs ∧
      Contract.dataBytes e false evs =
        (DataAccess.addresses ⟨false, addr a.validatorIndex, 8⟩).filter
          (fun p => !decide (Contract.stack e p) && !decide (Contract.image e p)) ∧
      Contract.dataBytes e true evs =
        (DataAccess.addresses ⟨true, addr a.out, 8⟩).filter
          (fun p => !decide (Contract.stack e p) && !decide (Contract.image e p)) ∧
      Contract.project e f evs =
        { status := 0
          after := fun p => f.mem.read8 p
          reads := Contract.dataBytes e false evs
          writes := Contract.dataBytes e true evs
          calls := []
          effects := []
          stack := 0
          steps := 5 } ∧
      evs.length = 5 ∧
      (∀ p ∈ Contract.dataBytes e false evs, spec.readable m a p) ∧
      (∀ p ∈ Contract.dataBytes e true evs, spec.writable m a p) ∧
      HoldsU64 (fun p => f.mem.read8 p) a.out (ref m a) ∧
      (∀ p, ¬spec.writable m a p → f.mem.read8 p = m p) ∧
      Contract.Returned e f := by
  obtain ⟨hprog, hbytes, hoff0, hmkEv⟩ := hfix
  obtain ⟨_halign_v, _halign_o, hfit_v, hfit_o, _hapart⟩ := hentry
  unfold Fits at hfit_v hfit_o
  have hload := hadm.loaded
  have hrun0 := hadm.running
  have hpc0 : e.state.pc = e.base := by rw [hadm.pc, hoff0]; simp
  let s0 := e.state
  have hx0 : s0.readReg64 (.gpr 0#5) = addr a.validatorIndex := by
    have h := hadm.argRegs 0 (by simp [argsList])
    simpa [argReg, argsList, addr] using h
  have hx1 : s0.readReg64 (.gpr 1#5) = addr a.out := by
    have h := hadm.argRegs 1 (by simp [argsList])
    simpa [argReg, argsList, addr] using h
  have hcanR : s0.mem.canRead (addr a.validatorIndex) 8 = true := by
    apply canRead_of_pointwise
    intro j hj
    apply hadm.readPerm
    unfold spec readable Within
    rw [addr_add_nat a.validatorIndex j (by omega)]
    simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.validatorIndex + j < 2 ^ 64)]
    omega
  have hcanW : s0.mem.canWrite (addr a.out) 8 = true := by
    apply canWrite_of_pointwise
    intro j hj
    refine (hadm.writePerm _ ?_).2
    show Within a.out 8 (addr a.out + BitVec.ofNat 64 j)
    unfold Within
    rw [addr_add_nat a.out j (by omega)]
    simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.out + j < 2 ^ 64)]
    omega
  have hfetch0 : e.prog.fetchMem s0.mem s0.pc = some i0 := by
    rw [hprog, hpc0]
    simpa [dec0] using fetch_word_at e.base words0 s0.mem (hprog ▸ hload) ⟨0, by decide⟩
  let s1 := e.prog.evalInst i0 s0
  obtain ⟨hpc1, hmem1, hst1, hsp1, hx9_1, hreg1⟩ := step_i0 e.prog s0 (hx0 ▸ hcanR)
  have hfetch1 : e.prog.fetchMem s1.mem s1.pc = some i1 := by
    rw [hprog, hmem1, hpc1, hpc0]
    simpa [dec1] using fetch_word_at e.base words0 s0.mem (hprog ▸ hload) ⟨1, by decide⟩
  let s2 := e.prog.evalInst i1 s1
  obtain ⟨hpc2, hmem2, hst2, hsp2, hx9_2, hreg2⟩ := step_i1 e.prog s1
  have hfetch2 : e.prog.fetchMem s2.mem s2.pc = some i2 := by
    rw [hprog, hmem2, hmem1, hpc2, hpc1, hpc0, BitVec.add_assoc,
      show (4#64 + 4#64 : BitVec 64) = 4#64 * 2#64 by decide]
    simpa [dec2] using fetch_word_at e.base words0 s0.mem (hprog ▸ hload) ⟨2, by decide⟩
  let s3 := e.prog.evalInst i2 s2
  have hx1_2 : s2.readReg64 (.gpr 1#5) = addr a.out := by
    rw [hreg2 _ (by decide), hreg1 _ (by decide), hx1]
  have hcanW2 : s2.mem.canWrite (s2.readReg64 (.gpr 1#5)) 8 = true := by
    rw [hmem2, hmem1, hx1_2]; exact hcanW
  obtain ⟨hpc3, hmem3, hst3, hsp3, hreg3⟩ := step_i2 e.prog s2 hcanW2
  have hload3 : e.prog.CodeLoaded s3.mem := by
    rw [hprog]
    have hcl0 : (Arm64.Program.ofWords e.base words0.toList).CodeLoaded s0.mem := hprog ▸ hload
    rw [Arm64.Program.CodeLoaded] at hcl0 ⊢
    rw [hmem3, hmem2, hmem1, hx1_2]
    refine ⟨hcl0.1, hcl0.2.1, fun i hi => ?_⟩
    have hlen : (Arm64.Program.ofWords e.base words0.toList).code.length = 20 := by
      rw [ofWords_code_length]; decide
    have hi20 : i < 20 := hlen ▸ hi
    have hnotW : ¬Within a.out 8 (e.base + BitVec.ofNat 64 i) := by
      intro hw
      apply hadm.dataApart _ hw
      unfold Contract.image Within
      rw [hbytes]
      have hfit_code : e.base.toNat + 20 ≤ 2 ^ 64 := by
        have hcl_fit := hcl0.2.1
        rw [hlen] at hcl_fit
        exact hcl_fit
      have hadd : (e.base + BitVec.ofNat 64 i).toNat = e.base.toNat + i := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega)]
      rw [hadd]
      change e.base.toNat ≤ e.base.toNat + i ∧ e.base.toNat + i < e.base.toNat + bytes0.size
      have hbs : bytes0.size = 20 := by decide
      omega
    have h0 := hcl0.2.2 i hi
    refine ⟨?_, ?_, ?_⟩
    · change (s0.mem.write64 (addr a.out) _).read8 (e.base + BitVec.ofNat 64 i) = _
      rw [write64_read8_outside s0.mem a.out _ _ hfit_o hnotW]
      exact h0.1
    · change (s0.mem.write64 (addr a.out) _).perm _ = _
      rw [write64_perm]; exact h0.2.1
    · change (s0.mem.write64 (addr a.out) _).isLazyFree _ = false
      exact write64_isLazyFree _ _ _ _ h0.2.2
  have hfetch3 : e.prog.fetchMem s3.mem s3.pc = some i3 := by
    rw [hprog, hpc3, hpc2, hpc1, hpc0, BitVec.add_assoc, BitVec.add_assoc,
      show (4#64 + (4#64 + 4#64) : BitVec 64) = 4#64 * 3#64 by decide]
    simpa [dec3] using fetch_word_at e.base words0 s3.mem (hprog ▸ hload3) ⟨3, by decide⟩
  let s4 := e.prog.evalInst i3 s3
  obtain ⟨hpc4, hmem4, hst4, hsp4, hx0_4, hreg4⟩ := step_i3 e.prog s3
  have hfetch4 : e.prog.fetchMem s4.mem s4.pc = some i4 := by
    rw [hprog, hmem4, hpc4, hpc3, hpc2, hpc1, hpc0, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc,
      show (4#64 + (4#64 + (4#64 + 4#64)) : BitVec 64) = 4#64 * 4#64 by decide]
    simpa [dec4] using fetch_word_at e.base words0 s3.mem (hprog ▸ hload3) ⟨4, by decide⟩
  let s5 := e.prog.evalInst i4 s4
  have hx30_4 : s4.readReg64 (.gpr 30#5) = Contract.ret e := by
    rw [hreg4 _ (by decide), hreg3 _, hreg2 _ (by decide), hreg1 _ (by decide)]
    rfl
  obtain ⟨hpc5, hmem5, hst5, hsp5, hreg5⟩ := step_i4 e.prog s4 (Contract.ret e) hx30_4
  have hdwalk : DWalk e.prog e.mkEvent 0 s0 s5
      [e.mkEvent i0 s0, e.mkEvent i1 s1, e.mkEvent i2 s2, e.mkEvent i3 s3, e.mkEvent i4 s4] := by
    refine dwalk_flat_step hrun0 hfetch0 (by rfl) (by rfl) ?_
    refine dwalk_flat_step (by rw [hst1]; exact hrun0) hfetch1 (by rfl) (by rfl) ?_
    refine dwalk_flat_step (by rw [hst2, hst1]; exact hrun0) hfetch2 (by rfl) (by rfl) ?_
    refine dwalk_flat_step (by rw [hst3, hst2, hst1]; exact hrun0) hfetch3 (by rfl) (by rfl) ?_
    exact DWalk.last (by rw [hst4, hst3, hst2, hst1]; exact hrun0) hfetch4 (by rfl)
      (by rw [hst5, hst4, hst3, hst2, hst1]; exact hrun0)
  have hx9_2_val : s2.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (ref m a) := by
    rw [hx9_2, hx9_1, hx0]
    have h64 : (s0.mem.read64 (addr a.validatorIndex)).toNat = u64At m a.validatorIndex := by
      rw [read64_eq_u64At s0.mem a.validatorIndex hfit_v]
      congr 1; funext p; exact hadm.memory p
    have h64bv : s0.mem.read64 (addr a.validatorIndex) = BitVec.ofNat 64 (u64At m a.validatorIndex) := by
      apply BitVec.eq_of_toNat_eq
      rw [h64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u64At_lt m a.validatorIndex)]
    rw [h64bv]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (ref_lt m a), ref_eq_mask]
  have hmem_s5 : ∀ p, s5.mem.read8 p = (s0.mem.write64 (addr a.out) (BitVec.ofNat 64 (ref m a))).read8 p := by
    intro p
    rw [hmem5, hmem4, hmem3, hmem2, hmem1, hx1_2, hx9_2_val]
  have hholds : HoldsU64 (fun p => s5.mem.read8 p) a.out (ref m a) := by
    refine ⟨ref_lt m a, ?_⟩
    have hu : u64At (fun p => s5.mem.read8 p) a.out =
        u64At (fun p => (s0.mem.write64 (addr a.out) (BitVec.ofNat 64 (ref m a))).read8 p) a.out := by
      congr 1; funext p; exact hmem_s5 p
    rw [hu, readLE_write64 _ a.out _ hfit_o, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (ref_lt m a)]
  have hout : ∀ p, ¬spec.writable m a p → s5.mem.read8 p = m p := by
    intro p hnw
    rw [hmem_s5 p, write64_read8_outside s0.mem a.out _ p hfit_o hnw]
    exact hadm.memory p
  have hret : Contract.Returned e s5 := by
    refine ⟨hpc5, ?_, ?_, ?_⟩
    · rw [hsp5, hsp4, hsp3, hsp2, hsp1]
    · intro k hk19 hk29
      have hk0 : argReg k ≠ .gpr 0#5 := by
        unfold argReg
        rcases (by omega : k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 ∨
          k = 25 ∨ k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hk9 : argReg k ≠ .gpr 9#5 := by
        unfold argReg
        rcases (by omega : k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 ∨
          k = 25 ∨ k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have harg_gpr : ∃ g : BitVec 5, argReg k = .gpr g ∧ g ≠ 0#5 ∧ g ≠ 9#5 := by
        refine ⟨BitVec.ofNat 5 k, rfl, ?_, ?_⟩
        · intro h; apply hk0; unfold argReg; rw [h]
        · intro h; apply hk9; unfold argReg; rw [h]
      rcases harg_gpr with ⟨g, hg, hg0, hg9⟩
      rw [hg, hreg5 g, hreg4 g hg0, hreg3 g, hreg2 g hg9, hreg1 g hg9]
    · have hx18_0 : (18#5 : BitVec 5) ≠ 0#5 := by decide
      have hx18_9 : (18#5 : BitVec 5) ≠ 9#5 := by decide
      change s5.readReg64 (.gpr 18#5) = s0.readReg64 (.gpr 18#5)
      rw [hreg5 18#5, hreg4 18#5 hx18_0, hreg3 18#5, hreg2 18#5 hx18_9, hreg1 18#5 hx18_9]
  let evs := [e.mkEvent i0 s0, e.mkEvent i1 s1, e.mkEvent i2 s2, e.mkEvent i3 s3, e.mkEvent i4 s4]
  have ha0 : (e.mkEvent i0 s0).accesses = [⟨false, addr a.validatorIndex, 8⟩] := by
    rw [hmkEv]; dsimp [mkEv, i0, dataAccesses, Arm64.evalAddrMode, Arm64.MemWidth.bytes]
    rw [hx0, BitVec.add_zero]
  have ha1 : (e.mkEvent i1 s1).accesses = [] := by rw [hmkEv]; rfl
  have ha2 : (e.mkEvent i2 s2).accesses = [⟨true, addr a.out, 8⟩] := by
    rw [hmkEv]; dsimp [mkEv, i2, dataAccesses, Arm64.evalAddrMode, Arm64.MemWidth.bytes]
    rw [hx1_2, BitVec.add_zero]
  have ha3 : (e.mkEvent i3 s3).accesses = [] := by rw [hmkEv]; rfl
  have ha4 : (e.mkEvent i4 s4).accesses = [] := by rw [hmkEv]; rfl
  have hev_r : Contract.dataBytes e false evs =
      (DataAccess.addresses ⟨false, addr a.validatorIndex, 8⟩).filter
        (fun p => !decide (Contract.stack e p) && !decide (Contract.image e p)) := by
    simp only [Contract.dataBytes, evs, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      ha0, ha1, ha2, ha3, ha4]
    rfl
  have hev_w : Contract.dataBytes e true evs =
      (DataAccess.addresses ⟨true, addr a.out, 8⟩).filter
        (fun p => !decide (Contract.stack e p) && !decide (Contract.image e p)) := by
    simp only [Contract.dataBytes, evs, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      ha0, ha1, ha2, ha3, ha4]
    rfl
  have hcalls : Contract.calls e evs = [] := by
    apply calls_eq_nil_of_all
    intro ev hev
    simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl <;> rw [hmkEv] <;> rfl
  have hstk : Contract.stackUse e evs = 0 := by
    apply stackUse_eq_zero_of_sp
    intro ev hev
    simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl <;> rw [hmkEv] <;> dsimp [mkEv]
    · exact hsp1
    · rw [hsp2, hsp1]
    · rw [hsp3, hsp2, hsp1]
    · rw [hsp4, hsp3, hsp2, hsp1]
  have hs5_x0 : s5.readReg64 (argReg 0) = 0#64 := by
    change s5.readReg64 (.gpr 0#5) = 0#64
    rw [hreg5 0#5, hx0_4]
  have hproj : Contract.project e s5 evs =
      { status := 0
        after := fun p => s5.mem.read8 p
        reads := Contract.dataBytes e false evs
        writes := Contract.dataBytes e true evs
        calls := []
        effects := []
        stack := 0
        steps := 5 } := by
    unfold Contract.project
    rw [hs5_x0, hcalls, hstk]
    rfl
  refine ⟨s5, evs, hdwalk, hev_r, hev_w, hproj, rfl, ?_, ?_, hholds, hout, hret⟩
  · intro p hp
    rw [hev_r] at hp
    simp only [List.mem_filter, DataAccess.addresses, List.mem_map, List.mem_range,
      Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hp
    rcases hp.1 with ⟨j, hj, rfl⟩
    unfold spec readable Within
    rw [addr_add_nat a.validatorIndex j (by omega)]
    simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.validatorIndex + j < 2 ^ 64)]
    omega
  · intro p hp
    rw [hev_w] at hp
    simp only [List.mem_filter, DataAccess.addresses, List.mem_map, List.mem_range,
      Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hp
    rcases hp.1 with ⟨j, hj, rfl⟩
    unfold spec writable Within
    rw [addr_add_nat a.out j (by omega)]
    simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.out + j < 2 ^ 64)]
    omega

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a hentry ⟨hfix, hadm⟩
  obtain ⟨f, evs, hwalk, _hev_r, _hev_w, hproj, hlen, hr_ok, hw_ok, hholds, hout, hret⟩ :=
    eval_fn e m a hentry hfix hadm
  refine ⟨⟨f, Contract.project e f evs, ⟨evs, hwalk, rfl⟩⟩, ?_⟩
  intro f' run' ⟨evs', hwalk', hproj'⟩
  obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk hwalk'
  rw [hproj', hproj]
  refine ⟨?_, hret⟩
  refine
    { result := ⟨rfl, hholds⟩
      writes := fun p hp => Or.inl (hw_ok p hp)
      reads := fun p hp => Or.inl (hr_ok p hp)
      unchanged := fun p hnw _ _ => hout p hnw
      rollback := fun hnz => by simp at hnz
      noFailedEffects := fun hnz => by simp at hnz
      calls := fun c hc => by nomatch hc
      stack := by dsimp [spec, stackBound]; simp
      steps := by dsimp [stepBound]; decide
      effects := rfl }

private theorem filter_pred_eq (e₁ e₂ : Contract.Env)
    (hbase : e₁.base = e₂.base) (htext : e₁.textBytes = e₂.textBytes)
    (hsp : e₁.state.sp = e₂.state.sp) (hsb : e₁.stackBytes = e₂.stackBytes) :
    (fun p => !decide (Contract.stack e₁ p) && !decide (Contract.image e₁ p)) =
    (fun p => !decide (Contract.stack e₂ p) && !decide (Contract.image e₂ p)) := by
  funext p
  have hs : decide (Contract.stack e₁ p) = decide (Contract.stack e₂ p) := by
    simp only [decide_eq_decide]; unfold Contract.stack; rw [hsp, hsb]
  have hi : decide (Contract.image e₁ p) = decide (Contract.image e₂ p) := by
    simp only [decide_eq_decide]; unfold Contract.image; rw [hbase, htext]
  rw [hs, hi]

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2 ⟨hfix1, hadm1⟩ ⟨hfix2, hadm2⟩
    hpub _hagree hex1 hex2
  obtain ⟨f1', evs1, hwalk1, hev1_r, hev1_w, hproj1, _, _, _, _, _, _⟩ :=
    eval_fn e₁ m₁ a hent1 hfix1 hadm1
  obtain ⟨f2', evs2, hwalk2, hev2_r, hev2_w, hproj2, _, _, _, _, _, _⟩ :=
    eval_fn e₂ m₂ a hent2 hfix2 hadm2
  rcases hex1 with ⟨evs1', hw1', rfl⟩
  rcases hex2 with ⟨evs2', hw2', rfl⟩
  obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk1 hw1'
  obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk2 hw2'
  obtain ⟨hbase, htext, _heoff, hsb_eq, _hpc_eq, hsp_eq, _⟩ := hpub
  have hpred_eq := filter_pred_eq e₁ e₂ hbase htext hsp_eq hsb_eq
  rw [hproj1, hproj2]
  refine ⟨?_, ?_, rfl, rfl, rfl⟩
  · rw [hev1_r, hev2_r, hpred_eq]
  · rw [hev1_w, hev2_w, hpred_eq]

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let a : Args := ⟨0x20000, 0x20100⟩
  let base : BitVec 64 := 0x1000#64
  let prog := Arm64.Program.ofWords base words0.toList
  let sp : BitVec 64 := 0x10000#64
  let lr : BitVec 64 := 0x30000#64
  have hlen : prog.code.length = 20 := by
    change (Arm64.Program.ofWords base words0.toList).code.length = 20
    rw [ofWords_code_length]; decide
  let mem : Arm64.Memory :=
    { cells := fun p =>
        if h : base.toNat ≤ p.toNat ∧ p.toNat < base.toNat + prog.code.length then
          some (some Perm.rx, prog.code[p.toNat - base.toNat]'(by omega))
        else if 0x20000 ≤ p.toNat ∧ p.toNat < 0x20008 then
          some (some Perm.ro, 0#8)
        else if 0x20100 ≤ p.toNat ∧ p.toNat < 0x20108 then
          some (some Perm.rw, 0#8)
        else none }
  let regs0 : Arm64.RegFile :=
    ((Arm64.RegFile.empty.write 0#5 (addr a.validatorIndex)).write 1#5 (addr a.out)).write 30#5 lr
  let s : Arm64.State :=
    { regs := regs0
      sp := sp
      pc := base
      mem := mem
      status := .Running }
  let e : Contract.Env :=
    { state := s
      prog := prog
      base := base
      textBytes := bytes0.size
      calleeName := fun _ => ""
      mkEvent := mkEv
      stackBytes := 0
      entryOffset := 0 }
  have hloaded : prog.CodeLoaded mem := by
    rw [Arm64.Program.CodeLoaded]
    refine ⟨by decide, by rw [hlen]; decide, fun i hi => ?_⟩
    have hsub : (prog.base + BitVec.ofNat 64 i).toNat = base.toNat + i := by
      change (base + BitVec.ofNat 64 i).toNat = base.toNat + i
      have hi20 : i < 20 := hlen ▸ hi
      simp [base, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64)]
      omega
    have hcond : base.toNat ≤ (prog.base + BitVec.ofNat 64 i).toNat ∧
        (prog.base + BitVec.ofNat 64 i).toNat < base.toNat + prog.code.length := by
      rw [hsub]; exact ⟨Nat.le_add_right _ _, by omega⟩
    have hidx : (prog.base + BitVec.ofNat 64 i).toNat - base.toNat = i := by
      rw [hsub]; omega
    have hcell : mem.cells (prog.base + BitVec.ofNat 64 i) = some (some Perm.rx, prog.code[i]) := by
      dsimp only [mem]; simp only [hcond, and_self, ↓reduceDIte, hidx]
    change mem.read8 (prog.base + BitVec.ofNat 64 i) = prog.code[i] ∧
      mem.perm (prog.base + BitVec.ofNat 64 i) = some Perm.rx ∧
      mem.isLazyFree (prog.base + BitVec.ofNat 64 i) = false
    simp only [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hcell]
    exact ⟨trivial, rfl, rfl⟩
  refine ⟨e, fun p => mem.read8 p, a, ?_, ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
  · refine ⟨by decide, by decide, by unfold Fits a; decide, by unfold Fits a; decide,
      by unfold Apart a; left; decide⟩
  · refine
      { loaded := hloaded
        placed := by dsimp [e, base]; change (0x1000#64 : BitVec 64).toNat + bytes0.size ≤ 2 ^ 64; decide
        running := rfl
        pc := rfl
        memory := fun _ => rfl
        argCount := by decide
        argRegs := fun i hi => by
          have hi2 : i < 2 := hi
          rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
            simp [e, s, regs0, argReg, argsList, a, Arm64.State.readReg64,
              Arm64.RegFile.write, Arm64.RegFile.read]
        argFit := fun x hx => by
          simp [argsList, a] at hx
          rcases hx with rfl | rfl <;> decide
        spAligned := by dsimp [e, s, sp]
        stackBytes := rfl
        stackRoom := by dsimp [e, s, sp, spec, stackBound]; omega
        stackApart := fun p hp => by simp [Contract.stack, e, s] at hp; omega
        dataApart := fun p hw hc => by
          change 0x20100 ≤ p.toNat ∧ p.toNat < 0x20100 + 8 at hw
          unfold Contract.image Within at hc
          dsimp only [e, base] at hc
          change 0x1000 ≤ p.toNat ∧ p.toNat < 0x1000 + 20 at hc
          omega
        stackPerm := fun p hp => by simp [Contract.stack, e, s] at hp; omega
        readPerm := fun p hp => by
          change 0x20000 ≤ p.toNat ∧ p.toNat < 0x20008 at hp
          have hnot_code : ¬(base.toNat ≤ p.toNat ∧ p.toNat < base.toNat + prog.code.length) := by
            rw [hlen]; change ¬(0x1000 ≤ p.toNat ∧ p.toNat < 0x1000 + 20); omega
          have hcell : mem.cells p = some (some Perm.ro, 0#8) := by
            dsimp only [mem]
            simp only [hnot_code, ↓reduceDIte, hp, and_self, ↓reduceIte]
          dsimp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
            Arm64.Memory.perm, Arm64.Memory.isLazyFree, e, s]
          rw [hcell]; decide
        writePerm := fun p hp => by
          change 0x20100 ≤ p.toNat ∧ p.toNat < 0x20108 at hp
          have hnot_code : ¬(base.toNat ≤ p.toNat ∧ p.toNat < base.toNat + prog.code.length) := by
            rw [hlen]; change ¬(0x1000 ≤ p.toNat ∧ p.toNat < 0x1000 + 20); omega
          have hnot_ro : ¬(0x20000 ≤ p.toNat ∧ p.toNat < 0x20008) := by omega
          have hcell : mem.cells p = some (some Perm.rw, 0#8) := by
            dsimp only [mem]
            simp only [hnot_code, ↓reduceDIte, hnot_ro, ↓reduceIte, hp, and_self]
          dsimp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm,
            Arm64.Memory.allNoLazyFree, Arm64.Memory.perm, Arm64.Memory.isLazyFree, e, s]
          rw [hcell]; decide }

end Lantern.Proofs.ARM64.lantern_convert_validator_index_to_builder_index

namespace Lantern.ARM64.lantern_convert_validator_index_to_builder_index

abbrev machine : Lantern.Contract.Machine Lantern.Reference.ConvertValidatorIndexToBuilderIndex.Args :=
  Lantern.Proofs.ARM64.lantern_convert_validator_index_to_builder_index.machine

abbrev stepBound : Lantern.Reference.Memory → Lantern.Reference.ConvertValidatorIndexToBuilderIndex.Args → Nat :=
  Lantern.Proofs.ARM64.lantern_convert_validator_index_to_builder_index.stepBound

theorem equal : Lantern.Reference.ConvertValidatorIndexToBuilderIndex.spec.Equal .arm64 stepBound machine :=
  Lantern.Proofs.ARM64.lantern_convert_validator_index_to_builder_index.equal

theorem publicTrace : Lantern.Reference.ConvertValidatorIndexToBuilderIndex.spec.PublicTrace machine :=
  Lantern.Proofs.ARM64.lantern_convert_validator_index_to_builder_index.publicTrace

theorem nonVacuity :
    ∃ e m a, Lantern.Reference.ConvertValidatorIndexToBuilderIndex.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.ARM64.lantern_convert_validator_index_to_builder_index.nonVacuity

end Lantern.ARM64.lantern_convert_validator_index_to_builder_index
