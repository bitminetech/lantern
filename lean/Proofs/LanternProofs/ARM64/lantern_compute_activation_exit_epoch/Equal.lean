import LanternReference.ComputeActivationExitEpoch
import LanternModels.ARM64.lantern_compute_activation_exit_epochImage
import LanternProofs.ARM64.Contract
import LanternProofs.ARM64.Helpers

/-!
Formal verification of `lantern_compute_activation_exit_epoch` on ARM64
(`Armv8.0-A`, AAPCS64 2026Q3), covering all 7 guarantee groups of `ARCHITECTURE.md` section 8.
-/
namespace Lantern.Proofs.ARM64.lantern_compute_activation_exit_epoch

open Arm64
open Lantern.Models.ARM64
open Lantern.Models.ARM64.lantern_compute_activation_exit_epoch
open Lantern.Reference
open Lantern.Reference.ComputeActivationExitEpoch
open Lantern.Contract
open Lantern.Proofs.ARM64.Contract
open Lantern.Proofs.ARM64.Helpers

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 6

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

private def i0 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 2#5) (.Offset (.gpr 0#5) 0#64)
private def i1 : Arm64.Instr := .addSubImm .W64 .ADDS (.gpr 2#5) (.gpr 2#5) 5#12 false
private def i2 : Arm64.Instr := .bCond .CS 16#64
private def i3 : Arm64.Instr := .str .X64 (.gpr 2#5) (.Offset (.gpr 1#5) 0#64)
private def i4 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0
private def i5 : Arm64.Instr := .ret (.gpr 30#5)
private def i6 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 4#16 0
private def i7 : Arm64.Instr := .ret (.gpr 30#5)

private theorem dec0 : Arm64.decode words0[0] = some i0 := by decide
private theorem dec1 : Arm64.decode words0[1] = some i1 := by decide
private theorem dec2 : Arm64.decode words0[2] = some i2 := by decide
private theorem dec3 : Arm64.decode words0[3] = some i3 := by decide
private theorem dec4 : Arm64.decode words0[4] = some i4 := by decide
private theorem dec5 : Arm64.decode words0[5] = some i5 := by decide
private theorem dec6 : Arm64.decode words0[6] = some i6 := by decide
private theorem dec7 : Arm64.decode words0[7] = some i7 := by decide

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
        rw [hxy, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt hsum, Nat.zero_add, hdiv0]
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
    show a + 6 + 1 = a + 7 from rfl]
  rw [show BitVec.ofNat 64 a = BitVec.ofNat 64 (a + 0) from rfl,
    hor _ _ hb6, hor _ _ hb5, hor _ _ hb4,
    hor _ _ hb3, hor _ _ hb2, hor _ _ hb1, hor _ _ hb0]
  omega

private theorem write8_read8_ne (mem : Arm64.Memory) (a p : BitVec 64) (v : BitVec 8)
    (hne : p ≠ a) : (mem.write8 a v).read8 p = mem.read8 p := by
  simp [Arm64.Memory.read8, Arm64.Memory.write8, hne]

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

private theorem write8_read8_eq (m : Arm64.Memory) (a : BitVec 64) (v : BitVec 8) :
    (m.write8 a v).read8 a = v := by
  simp [Arm64.Memory.write8, Arm64.Memory.read8]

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
    have hk' : k < 2 ^ 64 := by omega
    have hsum : (addr a + BitVec.ofNat 64 k).toNat = a + k := by
      rw [BitVec.toNat_add, ha, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk',
        Nat.mod_eq_of_lt (by unfold Fits at hfit; omega)]
    have hp : p.toNat = a + k := by rw [heq]; exact hsum
    change a ≤ p.toNat ∧ p.toNat < a + 8; omega
  simp only [Arm64.Memory.write64]
  rw [write8_read8_ne _ _ _ _ (n 7 (by omega)),
    write8_read8_ne _ _ _ _ (n 6 (by omega)),
    write8_read8_ne _ _ _ _ (n 5 (by omega)),
    write8_read8_ne _ _ _ _ (n 4 (by omega)),
    write8_read8_ne _ _ _ _ (n 3 (by omega)),
    write8_read8_ne _ _ _ _ (n 2 (by omega)),
    write8_read8_ne _ _ _ _ (n 1 (by omega)),
    write8_read8_ne _ _ _ _ (by simpa using n 0 (by omega))]

private theorem write64_read64_eq (m : Arm64.Memory) (a : BitVec 64) (v : BitVec 64) :
    (m.write64 a v).read64 a = v := by
  have h64 : (m.write64 a v).read64 a =
      v.extractLsb' 56 8 ++ v.extractLsb' 48 8 ++ v.extractLsb' 40 8 ++
      v.extractLsb' 32 8 ++ v.extractLsb' 24 8 ++ v.extractLsb' 16 8 ++
      v.extractLsb' 8 8 ++ v.extractLsb' 0 8 := by
    unfold Arm64.Memory.read64
    rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl, write64_read8_at _ _ _ 0 (by omega),
      show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, write64_read8_at _ _ _ 1 (by omega),
      show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, write64_read8_at _ _ _ 2 (by omega),
      show (3#64 : BitVec 64) = BitVec.ofNat 64 3 from rfl, write64_read8_at _ _ _ 3 (by omega),
      show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, write64_read8_at _ _ _ 4 (by omega),
      show (5#64 : BitVec 64) = BitVec.ofNat 64 5 from rfl, write64_read8_at _ _ _ 5 (by omega),
      show (6#64 : BitVec 64) = BitVec.ofNat 64 6 from rfl, write64_read8_at _ _ _ 6 (by omega),
      show (7#64 : BitVec 64) = BitVec.ofNat 64 7 from rfl, write64_read8_at _ _ _ 7 (by omega)]
  rw [h64]
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [BitVec.getElem_append, BitVec.getElem_extractLsb']
  by_cases h0 : i < 8
  · simp [h0, BitVec.getLsbD_eq_getElem, hi]
  · by_cases h1 : i - 8 < 8
    · simp [h0, h1, show 8 + (i - 8) = i by omega, BitVec.getLsbD_eq_getElem, hi]
    · by_cases h2 : i - 8 - 8 < 8
      · simp [h0, h1, h2, show 16 + (i - 8 - 8) = i by omega, BitVec.getLsbD_eq_getElem, hi]
      · by_cases h3 : i - 8 - 8 - 8 < 8
        · simp [h0, h1, h2, h3, show 24 + (i - 8 - 8 - 8) = i by omega, BitVec.getLsbD_eq_getElem, hi]
        · by_cases h4 : i - 8 - 8 - 8 - 8 < 8
          · simp [h0, h1, h2, h3, h4, show 32 + (i - 8 - 8 - 8 - 8) = i by omega, BitVec.getLsbD_eq_getElem, hi]
          · by_cases h5 : i - 8 - 8 - 8 - 8 - 8 < 8
            · simp [h0, h1, h2, h3, h4, h5, show 40 + (i - 8 - 8 - 8 - 8 - 8) = i by omega, BitVec.getLsbD_eq_getElem, hi]
            · by_cases h6 : i - 8 - 8 - 8 - 8 - 8 - 8 < 8
              · simp [h0, h1, h2, h3, h4, h5, h6, show 48 + (i - 8 - 8 - 8 - 8 - 8 - 8) = i by omega, BitVec.getLsbD_eq_getElem, hi]
              · simp [h0, h1, h2, h3, h4, h5, h6, show 56 + (i - 8 - 8 - 8 - 8 - 8 - 8 - 8) = i by omega, BitVec.getLsbD_eq_getElem, hi]

private theorem step_i0 (prog : Arm64.Program) (s : Arm64.State) (src : BitVec 64)
    (hx0 : s.readReg64 (.gpr 0#5) = src) (hcan : s.mem.canRead src 8 = true) :
    let s' := prog.evalInst i0 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr 2#5) = s.mem.read64 src ∧
    (∀ k : BitVec 5, k ≠ 2#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  simp only [Arm64.Program.evalInst, i0, Arm64.execInstWithSvc, execLdr, checkAddrSPAligned,
    checkRegSPAligned, evalAddrMode, AddrMode.baseReg, Arm64.State.writeReg,
    Arm64.MemWidth.bytes, Arm64.Memory.readSized, hx0, BitVec.add_zero, hcan,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, Arm64.State.advancePC]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ (by decide) _

private theorem step_i1 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i1 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr 2#5) = s.readReg64 (.gpr 2#5) + 5#64 ∧
    s'.pstate.c = decide (2 ^ 64 ≤ (s.readReg64 (.gpr 2#5)).toNat + 5) ∧
    (∀ k : BitVec 5, k ≠ 2#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · change (s.writeReg64 (.gpr 2#5) (AddWithCarry64 (s.readReg64 (.gpr 2#5)) 5#64 false).1).readReg64 (.gpr 2#5) = _
    rw [writeReg64_readReg64_same _ _ (by decide), addWithCarry64_false_res]
  · change (AddWithCarry64 (s.readReg64 (.gpr 2#5)) 5#64 false).2.c = _
    rw [addWithCarry64_false_c]; rfl
  · intro k hk
    change (s.writeReg64 (.gpr 2#5) _).readReg64 (.gpr k) = _
    exact writeReg64_readReg64_diff _ _ _ _ hk

private theorem step_i2 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i2 s
    s'.pc = (if s.pstate.c then s.pc + 16#64 else s.pc + 4#64) ∧
    s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  by_cases hc : s.pstate.c = true
  · have heq : prog.evalInst i2 s = { s with pc := s.pc + 16#64 } := by
      change (if s.pstate.c then { s with pc := s.pc + 16#64 } else s.advancePC) = _
      simp [hc]
    rw [heq]; simp only [hc, ↓reduceIte]
    exact ⟨trivial, trivial, trivial, trivial, fun _ => rfl⟩
  · have heq : prog.evalInst i2 s = s.advancePC := by
      change (if s.pstate.c then { s with pc := s.pc + 16#64 } else s.advancePC) = _
      simp [hc]
    rw [heq]; simp only [hc, Bool.false_eq_true, ↓reduceIte]
    exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_i3 (prog : Arm64.Program) (s : Arm64.State) (dst v : BitVec 64)
    (hx1 : s.readReg64 (.gpr 1#5) = dst) (hx2 : s.readReg64 (.gpr 2#5) = v)
    (hcan : s.mem.canWrite dst 8 = true) :
    let s' := prog.evalInst i3 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem.write64 dst v ∧
    s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  simp only [Arm64.Program.evalInst, i3, Arm64.execInstWithSvc, execStr, checkAddrSPAligned,
    checkRegSPAligned, evalAddrMode, AddrMode.baseReg, Arm64.MemWidth.bytes,
    Arm64.Memory.writeSized, hx1, BitVec.add_zero, hcan, hx2,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, Arm64.State.advancePC, Arm64.State.setMem]
  exact ⟨trivial, trivial, trivial, trivial, fun _ => rfl⟩

private theorem step_i4 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i4 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr 0#5) = 0#64 ∧
    (∀ k : BitVec 5, k ≠ 0#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  simp only [Arm64.Program.evalInst, i4, Arm64.execInstWithSvc, execMoveWide,
    Arm64.State.writeReg, Arm64.State.advancePC]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ (by decide) _

private theorem step_i6 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i6 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr 0#5) = 4#64 ∧
    (∀ k : BitVec 5, k ≠ 0#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  simp only [Arm64.Program.evalInst, i6, Arm64.execInstWithSvc, execMoveWide,
    Arm64.State.writeReg, Arm64.State.advancePC]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ (by decide) _

private theorem step_ret (prog : Arm64.Program) (s : Arm64.State) (target : BitVec 64)
    (hx30 : s.readReg64 (.gpr 30#5) = target) :
    let s' := prog.evalInst i5 s
    s'.pc = target ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  simp only [Arm64.Program.evalInst, i5, Arm64.execInstWithSvc, hx30, Arm64.State.setPC]
  exact ⟨trivial, trivial, trivial, trivial, fun _ => rfl⟩

private theorem dwalk_flat_step_eq {prog : Arm64.Program} {mkEv : Arm64.Instr → Arm64.State → Event}
    {s s1 t : Arm64.State} {i : Arm64.Instr} {evs : List Event}
    (hrun : s.status = .Running) (hfetch : prog.fetchMem s.mem s.pc = some i)
    (hret : isReturn i = false) (hcall : isCall i = false)
    (hs1 : s1 = prog.evalInst i s)
    (hrest : DWalk prog mkEv 0 s1 t evs) :
    DWalk prog mkEv 0 s t (mkEv i s :: evs) := by
  subst hs1
  exact dwalk_flat_step hrun hfetch hret hcall hrest

private theorem eval_fn (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (noOv : Bool)
    (hno_spec : if noOv = true then u64At m a.epoch + 5 < 2 ^ 64 else ¬(u64At m a.epoch + 5 < 2 ^ 64))
    (hentry : spec.entry m a) (hfix : fixEnv e)
    (hadm : Contract.Admissible (argsList a) (spec.stackBound .arm64 m a)
      (spec.readable m a) (spec.writable m a) e m) :
    ∃ f evs,
      DWalk e.prog e.mkEvent 0 e.state f evs ∧
      evs.flatMap Event.accesses =
        (if noOv = true then [⟨false, addr a.epoch, 8⟩, ⟨true, addr a.out, 8⟩]
         else [⟨false, addr a.epoch, 8⟩]) ∧
      Contract.project e f evs =
        { status := if noOv = true then Status.OK else Status.INVALID_OVERFLOW
          after := fun p => f.mem.read8 p
          reads := Contract.dataBytes e false evs
          writes := Contract.dataBytes e true evs
          calls := []
          effects := []
          stack := 0
          steps := if noOv = true then 6 else 5 } ∧
      evs.length = (if noOv = true then 6 else 5) ∧
      (noOv = true → ∀ p, f.mem.read8 p =
        (e.state.mem.write64 (addr a.out) (BitVec.ofNat 64 (u64At m a.epoch + 5))).read8 p) ∧
      (noOv = false → ∀ p, f.mem.read8 p = m p) ∧
      (∀ p, ¬spec.writable m a p → f.mem.read8 p = m p) ∧
      (∀ p ∈ Contract.dataBytes e false evs, spec.readable m a p) ∧
      (∀ p ∈ Contract.dataBytes e true evs, spec.writable m a p) ∧
      Contract.Returned e f := by
  rcases hentry with ⟨_, _, hfit_e, hfit_o, _⟩
  rcases hfix with ⟨hprog, htb, heoff, hmk⟩
  let s0 := e.state
  have hload := hadm.loaded
  have hrun0 : s0.status = .Running := hadm.running
  have hpc0 : s0.pc = e.base := by simpa [heoff] using hadm.pc
  have hx0 : s0.readReg64 (.gpr 0#5) = addr a.epoch := hadm.argRegs 0 (by simp [argsList])
  have hx1 : s0.readReg64 (.gpr 1#5) = addr a.out := hadm.argRegs 1 (by simp [argsList])
  have hcanR_e : s0.mem.canRead (addr a.epoch) 8 = true := by
    apply canRead_of_pointwise
    intro j hj
    apply hadm.readPerm
    rw [addr_add_nat a.epoch j (by unfold Fits at hfit_e; omega)]
    dsimp only [spec, readable, Within, addr, Lantern.Reference.addr]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit_e; omega)]
    omega
  have hcanW_o : s0.mem.canWrite (addr a.out) 8 = true := by
    apply canWrite_of_pointwise
    intro j hj
    refine (hadm.writePerm _ ?_).2
    rw [addr_add_nat a.out j (by unfold Fits at hfit_o; omega)]
    dsimp only [spec, writable, Within, addr, Lantern.Reference.addr]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit_o; omega)]
    omega
  -- Step 0: ldr x2, [x0]
  have hfetch0 : e.prog.fetchMem s0.mem s0.pc = some i0 := by
    rw [← dec0, hpc0, hprog]
    simpa [BitVec.mul_zero, BitVec.add_zero] using
      fetch_word_at e.base words0 s0.mem (by rw [← hprog]; exact hload) ⟨0, by decide⟩
  obtain ⟨s1, hs1_eq⟩ : ∃ s1 : Arm64.State, s1 = e.prog.evalInst i0 s0 := ⟨_, rfl⟩
  have hst0 := step_i0 e.prog s0 (addr a.epoch) hx0 hcanR_e
  rw [← hs1_eq] at hst0
  obtain ⟨hs1_pc0, hs1_mem, hs1_run0, hs1_sp, hs1_x2_0, hs1_regs⟩ := hst0
  have hs1_run : s1.status = .Running := by rw [hs1_run0, hrun0]
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * 1) := by rw [hs1_pc0, hpc0]
  have hs1_x2 : s1.readReg64 (.gpr 2#5) = BitVec.ofNat 64 (u64At m a.epoch) := by
    rw [hs1_x2_0]
    apply BitVec.eq_of_toNat_eq
    rw [read64_eq_u64At s0.mem a.epoch hfit_e, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (u64At_lt m a.epoch)]
    congr 1; funext p; exact hadm.memory p
  -- Step 1: adds x2, x2, #5
  have hfetch1 : e.prog.fetchMem s1.mem s1.pc = some i1 := by
    rw [← dec1, hs1_pc, hs1_mem, hprog]
    exact fetch_word_at e.base words0 s0.mem (by rw [← hprog]; exact hload) ⟨1, by decide⟩
  obtain ⟨s2, hs2_eq⟩ : ∃ s2 : Arm64.State, s2 = e.prog.evalInst i1 s1 := ⟨_, rfl⟩
  have hst1 := step_i1 e.prog s1
  rw [← hs2_eq] at hst1
  obtain ⟨hs2_pc0, hs2_mem0, hs2_run0, hs2_sp0, hs2_x2_0, hs2_c0, hs2_regs0⟩ := hst1
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * 2) := by
    rw [hs2_pc0, hs1_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs2_mem : s2.mem = s0.mem := by rw [hs2_mem0, hs1_mem]
  have hs2_run : s2.status = .Running := by rw [hs2_run0, hs1_run]
  have hs2_sp : s2.sp = s0.sp := by rw [hs2_sp0, hs1_sp]
  have hs2_x2 : s2.readReg64 (.gpr 2#5) = BitVec.ofNat 64 (u64At m a.epoch) + 5#64 := by
    rw [hs2_x2_0, hs1_x2]
  have hs2_c : s2.pstate.c = decide (2 ^ 64 ≤ u64At m a.epoch + 5) := by
    rw [hs2_c0, hs1_x2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u64At_lt m a.epoch)]
  have hs2_x1 : s2.readReg64 (.gpr 1#5) = addr a.out := by
    rw [hs2_regs0 1#5 (by decide), hs1_regs 1#5 (by decide), hx1]
  -- Step 2: b.cs +16
  have hfetch2 : e.prog.fetchMem s2.mem s2.pc = some i2 := by
    rw [← dec2, hs2_pc, hs2_mem, hprog]
    exact fetch_word_at e.base words0 s0.mem (by rw [← hprog]; exact hload) ⟨2, by decide⟩
  obtain ⟨s3, hs3_eq⟩ : ∃ s3 : Arm64.State, s3 = e.prog.evalInst i2 s2 := ⟨_, rfl⟩
  have hst2 := step_i2 e.prog s2
  rw [← hs3_eq] at hst2
  obtain ⟨hs3_pc0, hs3_mem0, hs3_run0, hs3_sp0, hs3_regs0⟩ := hst2
  have hs3_mem : s3.mem = s0.mem := by rw [hs3_mem0, hs2_mem]
  have hs3_run : s3.status = .Running := by rw [hs3_run0, hs2_run]
  have hs3_sp : s3.sp = s0.sp := by rw [hs3_sp0, hs2_sp]
  have hev0 : (e.mkEvent i0 s0).accesses = [⟨false, addr a.epoch, 8⟩] := by
    rw [hmk]; simp [mkEv, i0, dataAccesses, evalAddrMode, hx0]
  have hev1 : (e.mkEvent i1 s1).accesses = [] := by rw [hmk]; simp [mkEv, i1, dataAccesses]
  have hev2 : (e.mkEvent i2 s2).accesses = [] := by rw [hmk]; simp [mkEv, i2, dataAccesses]
  cases noOv
  · simp only [Bool.false_eq_true, ↓reduceIte] at hno_spec
    have hc_true : s2.pstate.c = true := by rw [hs2_c]; exact decide_eq_true (by omega)
    have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (4 * 6) := by
      rw [hs3_pc0, hc_true, ite_eq_left rfl, hs2_pc, BitVec.add_assoc]
      exact congrArg (e.base + ·) (by decide)
    -- Step 3 (off 24): movz x0, #4
    have hfetch6 : e.prog.fetchMem s3.mem s3.pc = some i6 := by
      rw [← dec6, hs3_pc, hs3_mem, hprog]
      exact fetch_word_at e.base words0 s0.mem (by rw [← hprog]; exact hload) ⟨6, by decide⟩
    obtain ⟨s4, hs4_eq⟩ : ∃ s4 : Arm64.State, s4 = e.prog.evalInst i6 s3 := ⟨_, rfl⟩
    have hst6 := step_i6 e.prog s3
    rw [← hs4_eq] at hst6
    obtain ⟨hs4_pc0, hs4_mem0, hs4_run0, hs4_sp0, hs4_x0, hs4_regs0⟩ := hst6
    have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (4 * 7) := by
      rw [hs4_pc0, hs3_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs4_mem : s4.mem = s0.mem := by rw [hs4_mem0, hs3_mem]
    have hs4_run : s4.status = .Running := by rw [hs4_run0, hs3_run]
    have hs4_sp : s4.sp = s0.sp := by rw [hs4_sp0, hs3_sp]
    have hs4_x30 : s4.readReg64 (.gpr 30#5) = Contract.ret e := by
      dsimp only [Contract.ret, argReg]
      rw [hs4_regs0 30#5 (by decide), hs3_regs0, hs2_regs0 30#5 (by decide), hs1_regs 30#5 (by decide)]
    -- Step 4 (off 28): ret
    have hfetch7 : e.prog.fetchMem s4.mem s4.pc = some i7 := by
      rw [← dec7, hs4_pc, hs4_mem, hprog]
      exact fetch_word_at e.base words0 s0.mem (by rw [← hprog]; exact hload) ⟨7, by decide⟩
    obtain ⟨s5, hs5_eq⟩ : ∃ s5 : Arm64.State, s5 = e.prog.evalInst i7 s4 := ⟨_, rfl⟩
    have hret_eq : i7 = i5 := rfl
    have hs5_eq' : s5 = e.prog.evalInst i5 s4 := by rw [← hret_eq]; exact hs5_eq
    have hst7 := step_ret e.prog s4 (Contract.ret e) hs4_x30
    rw [← hs5_eq'] at hst7
    obtain ⟨hs5_pc0, hs5_mem0, hs5_run0, hs5_sp0, hs5_regs0⟩ := hst7
    have hs5_run : s5.status = .Running := by rw [hs5_run0, hs4_run]
    have hwalk4 : DWalk e.prog e.mkEvent 0 s4 s5 [e.mkEvent i7 s4] :=
      hs5_eq.symm ▸ DWalk.last hs4_run hfetch7 (by rw [hret_eq]; rfl) (by rw [← hs5_eq, hs5_run])
    have hwalk3 := dwalk_flat_step_eq hs3_run hfetch6 (by decide) (by decide) hs4_eq hwalk4
    have hwalk2 := dwalk_flat_step_eq hs2_run hfetch2 (by decide) (by decide) hs3_eq hwalk3
    have hwalk1 := dwalk_flat_step_eq hs1_run hfetch1 (by decide) (by decide) hs2_eq hwalk2
    have hwalk0 := dwalk_flat_step_eq hrun0 hfetch0 (by decide) (by decide) hs1_eq hwalk1
    have hev6 : (e.mkEvent i6 s3).accesses = [] := by rw [hmk]; simp [mkEv, i6, dataAccesses]
    have hev7 : (e.mkEvent i7 s4).accesses = [] := by
      rw [hmk]; simp [mkEv, i7, dataAccesses]
    let evs := [e.mkEvent i0 s0, e.mkEvent i1 s1, e.mkEvent i2 s2, e.mkEvent i6 s3, e.mkEvent i7 s4]
    have hevs_acc : evs.flatMap Event.accesses = [⟨false, addr a.epoch, 8⟩] := by
      simp [evs, hev0, hev1, hev2, hev6, hev7]
    have hcalls : Contract.calls e evs = [] := by
      apply calls_eq_nil_of_all
      intro ev hev
      simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl <;> rw [hmk] <;> rfl
    have hstk : Contract.stackUse e evs = 0 := by
      apply stackUse_eq_zero_of_sp
      intro ev hev
      simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl <;> rw [hmk]
      · rfl
      · exact hs1_sp
      · exact hs2_sp
      · exact hs3_sp
      · exact hs4_sp
    have hreads_sub : ∀ p ∈ Contract.dataBytes e false evs, spec.readable m a p := by
      intro p hp
      unfold Contract.dataBytes at hp
      rw [hevs_acc] at hp
      simp [DataAccess.addresses] at hp
      rcases hp.1 with ⟨j, hj, rfl⟩
      rw [addr_add_nat a.epoch j (by unfold Fits at hfit_e; omega)]
      dsimp only [spec, readable, Within, addr, Lantern.Reference.addr]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit_e; omega)]
      omega
    have hwrites_nil : Contract.dataBytes e true evs = [] := by
      unfold Contract.dataBytes
      rw [hevs_acc]
      rfl
    have hret_s5 : Contract.Returned e s5 := by
      refine ⟨hs5_pc0, hs5_sp0.trans hs4_sp, ?_, ?_⟩
      · intro i hi1 hi2
        have hne0 : (BitVec.ofNat 5 i) ≠ 0#5 := by
          intro h; have := congrArg BitVec.toNat h; simp [Nat.mod_eq_of_lt (by omega : i < 32)] at this; omega
        change s5.readReg64 (.gpr (BitVec.ofNat 5 i)) = s0.readReg64 (.gpr (BitVec.ofNat 5 i))
        rw [hs5_regs0, hs4_regs0 _ hne0, hs3_regs0,
          hs2_regs0 _ (by intro h; have := congrArg BitVec.toNat h; simp [Nat.mod_eq_of_lt (by omega : i < 32)] at this; omega),
          hs1_regs _ (by intro h; have := congrArg BitVec.toNat h; simp [Nat.mod_eq_of_lt (by omega : i < 32)] at this; omega)]
      · change s5.readReg64 (.gpr 18#5) = s0.readReg64 (.gpr 18#5)
        rw [hs5_regs0, hs4_regs0 _ (by decide), hs3_regs0,
          hs2_regs0 _ (by decide), hs1_regs _ (by decide)]
    have hmem_s5 : ∀ p, s5.mem.read8 p = m p := fun p => by
      rw [hs5_mem0, hs4_mem, hadm.memory p]
    have hstatus : (s5.readReg64 (argReg 0)).toNat = 4 := by
      change (s5.readReg64 (.gpr 0#5)).toNat = 4
      rw [hs5_regs0, hs4_x0]; rfl
    refine ⟨s5, evs, hwalk0, ?_, ?_, rfl, ?_, ?_, ?_, hreads_sub, ?_, hret_s5⟩
    · simpa using hevs_acc
    · unfold Contract.project
      rw [hstatus, hcalls, hstk]
      rfl
    · intro hneg; simp at hneg
    · intro _; exact hmem_s5
    · intro p _; exact hmem_s5 p
    · intro p hp; rw [hwrites_nil] at hp; simp at hp
  · simp only [↓reduceIte] at hno_spec
    have hc_false : s2.pstate.c = false := by rw [hs2_c]; exact decide_eq_false (by omega)
    have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (4 * 3) := by
      rw [hs3_pc0, hc_false, ite_eq_right (by decide), hs2_pc, BitVec.add_assoc]
      exact congrArg (e.base + ·) (by decide)
    have hval_eq : BitVec.ofNat 64 (u64At m a.epoch) + 5#64 = BitVec.ofNat 64 (u64At m a.epoch + 5) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (u64At_lt m a.epoch), Nat.mod_eq_of_lt (by decide : 5 < 2 ^ 64),
        Nat.mod_eq_of_lt hno_spec, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hno_spec]
    have hs3_x1 : s3.readReg64 (.gpr 1#5) = addr a.out := by rw [hs3_regs0, hs2_x1]
    have hs3_x2 : s3.readReg64 (.gpr 2#5) = BitVec.ofNat 64 (u64At m a.epoch + 5) := by
      rw [hs3_regs0, hs2_x2, hval_eq]
    -- Step 3 (off 12): str x2, [x1]
    have hfetch3 : e.prog.fetchMem s3.mem s3.pc = some i3 := by
      rw [← dec3, hs3_pc, hs3_mem, hprog]
      exact fetch_word_at e.base words0 s0.mem (by rw [← hprog]; exact hload) ⟨3, by decide⟩
    obtain ⟨s4, hs4_eq⟩ : ∃ s4 : Arm64.State, s4 = e.prog.evalInst i3 s3 := ⟨_, rfl⟩
    have hcanW_o3 : s3.mem.canWrite (addr a.out) 8 = true := by rw [hs3_mem]; exact hcanW_o
    have hst3 := step_i3 e.prog s3 (addr a.out) (BitVec.ofNat 64 (u64At m a.epoch + 5)) hs3_x1 hs3_x2 hcanW_o3
    rw [← hs4_eq] at hst3
    obtain ⟨hs4_pc0, hs4_mem0, hs4_run0, hs4_sp0, hs4_regs0⟩ := hst3
    have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (4 * 4) := by
      rw [hs4_pc0, hs3_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs4_mem : s4.mem = s0.mem.write64 (addr a.out) (BitVec.ofNat 64 (u64At m a.epoch + 5)) := by
      rw [hs4_mem0, hs3_mem]
    have hs4_run : s4.status = .Running := by rw [hs4_run0, hs3_run]
    have hs4_sp : s4.sp = s0.sp := by rw [hs4_sp0, hs3_sp]
    have hs4_loaded : e.prog.CodeLoaded s4.mem := by
      have hload' := hload
      unfold Arm64.Program.CodeLoaded at hload'
      rw [hs4_mem]
      unfold Arm64.Program.CodeLoaded
      refine ⟨hload'.1, hload'.2.1, fun idx hidx => ?_⟩
      have hcl := hload'.2.2 idx hidx
      have hnot : ¬Within a.out 8 (e.prog.base + BitVec.ofNat 64 idx) := by
        intro hw
        apply hadm.dataApart (e.prog.base + BitVec.ofNat 64 idx) hw
        unfold Contract.image Within
        have hp : e.prog.base + BitVec.ofNat 64 idx = e.base + BitVec.ofNat 64 idx := by
          rw [hprog]; rfl
        have hlen : e.prog.code.length = e.textBytes := by
          rw [hprog, htb, ofWords_code_length]; rfl
        have hpb : e.prog.base = e.base := by rw [hprog]; rfl
        rw [hp, ← hlen, ← hpb]
        have hadd_lt : (e.prog.base + BitVec.ofNat 64 idx).toNat = e.prog.base.toNat + idx := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64),
            Nat.mod_eq_of_lt (by have := hload'.2.1; omega)]
        rw [hadd_lt]
        exact ⟨Nat.le_add_right _ _, by omega⟩
      refine ⟨?_, ?_, ?_⟩
      · change (s0.mem.write64 (addr a.out) _).read8 _ = _
        rw [write64_read8_outside s0.mem a.out _ _ hfit_o hnot]; exact hcl.1
      · change (s0.mem.write64 (addr a.out) _).perm _ = _
        rw [write64_perm]; exact hcl.2.1
      · change (s0.mem.write64 (addr a.out) _).isLazyFree _ = false
        rw [write64_isLazyFree s0.mem _ _ _ hcl.2.2]
    -- Step 4 (off 16): movz x0, #0
    have hfetch4 : e.prog.fetchMem s4.mem s4.pc = some i4 := by
      rw [← dec4, hs4_pc, hprog]
      exact fetch_word_at e.base words0 s4.mem (by rw [← hprog]; exact hs4_loaded) ⟨4, by decide⟩
    obtain ⟨s5, hs5_eq⟩ : ∃ s5 : Arm64.State, s5 = e.prog.evalInst i4 s4 := ⟨_, rfl⟩
    have hst4 := step_i4 e.prog s4
    rw [← hs5_eq] at hst4
    obtain ⟨hs5_pc0, hs5_mem0, hs5_run0, hs5_sp0, hs5_x0, hs5_regs0⟩ := hst4
    have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (4 * 5) := by
      rw [hs5_pc0, hs4_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs5_mem : s5.mem = s4.mem := hs5_mem0
    have hs5_run : s5.status = .Running := by rw [hs5_run0, hs4_run]
    have hs5_sp : s5.sp = s0.sp := by rw [hs5_sp0, hs4_sp]
    have hs5_x30 : s5.readReg64 (.gpr 30#5) = Contract.ret e := by
      dsimp only [Contract.ret, argReg]
      rw [hs5_regs0 30#5 (by decide), hs4_regs0, hs3_regs0,
        hs2_regs0 30#5 (by decide), hs1_regs 30#5 (by decide)]
    -- Step 5 (off 20): ret
    have hfetch5 : e.prog.fetchMem s5.mem s5.pc = some i5 := by
      rw [← dec5, hs5_pc, hs5_mem, hprog]
      exact fetch_word_at e.base words0 s4.mem (by rw [← hprog]; exact hs4_loaded) ⟨5, by decide⟩
    obtain ⟨s6, hs6_eq⟩ : ∃ s6 : Arm64.State, s6 = e.prog.evalInst i5 s5 := ⟨_, rfl⟩
    have hst5 := step_ret e.prog s5 (Contract.ret e) hs5_x30
    rw [← hs6_eq] at hst5
    obtain ⟨hs6_pc0, hs6_mem0, hs6_run0, hs6_sp0, hs6_regs0⟩ := hst5
    have hs6_run : s6.status = .Running := by rw [hs6_run0, hs5_run]
    have hwalk5 : DWalk e.prog e.mkEvent 0 s5 s6 [e.mkEvent i5 s5] :=
      hs6_eq.symm ▸ DWalk.last hs5_run hfetch5 rfl (by rw [← hs6_eq, hs6_run])
    have hwalk4 := dwalk_flat_step_eq hs4_run hfetch4 (by decide) (by decide) hs5_eq hwalk5
    have hwalk3 := dwalk_flat_step_eq hs3_run hfetch3 (by decide) (by decide) hs4_eq hwalk4
    have hwalk2 := dwalk_flat_step_eq hs2_run hfetch2 (by decide) (by decide) hs3_eq hwalk3
    have hwalk1 := dwalk_flat_step_eq hs1_run hfetch1 (by decide) (by decide) hs2_eq hwalk2
    have hwalk0 := dwalk_flat_step_eq hrun0 hfetch0 (by decide) (by decide) hs1_eq hwalk1
    have hev3 : (e.mkEvent i3 s3).accesses = [⟨true, addr a.out, 8⟩] := by
      rw [hmk]; simp [mkEv, i3, dataAccesses, evalAddrMode, hs3_x1]
    have hev4 : (e.mkEvent i4 s4).accesses = [] := by rw [hmk]; simp [mkEv, i4, dataAccesses]
    have hev5 : (e.mkEvent i5 s5).accesses = [] := by rw [hmk]; simp [mkEv, i5, dataAccesses]
    let evs := [e.mkEvent i0 s0, e.mkEvent i1 s1, e.mkEvent i2 s2, e.mkEvent i3 s3, e.mkEvent i4 s4, e.mkEvent i5 s5]
    have hevs_acc : evs.flatMap Event.accesses =
        [⟨false, addr a.epoch, 8⟩, ⟨true, addr a.out, 8⟩] := by
      simp [evs, hev0, hev1, hev2, hev3, hev4, hev5]
    have hcalls : Contract.calls e evs = [] := by
      apply calls_eq_nil_of_all
      intro ev hev
      simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl | rfl <;> rw [hmk] <;> rfl
    have hstk : Contract.stackUse e evs = 0 := by
      apply stackUse_eq_zero_of_sp
      intro ev hev
      simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl | rfl <;> rw [hmk]
      · rfl
      · exact hs1_sp
      · exact hs2_sp
      · exact hs3_sp
      · exact hs4_sp
      · exact hs5_sp
    have hreads_sub : ∀ p ∈ Contract.dataBytes e false evs, spec.readable m a p := by
      intro p hp
      unfold Contract.dataBytes at hp
      rw [hevs_acc] at hp
      simp [DataAccess.addresses] at hp
      rcases hp.1 with ⟨j, hj, rfl⟩
      rw [addr_add_nat a.epoch j (by unfold Fits at hfit_e; omega)]
      dsimp only [spec, readable, Within, addr, Lantern.Reference.addr]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit_e; omega)]
      omega
    have hwrites_sub : ∀ p ∈ Contract.dataBytes e true evs, spec.writable m a p := by
      intro p hp
      unfold Contract.dataBytes at hp
      rw [hevs_acc] at hp
      simp [DataAccess.addresses] at hp
      rcases hp.1 with ⟨j, hj, rfl⟩
      rw [addr_add_nat a.out j (by unfold Fits at hfit_o; omega)]
      dsimp only [spec, writable, Within, addr, Lantern.Reference.addr]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit_o; omega)]
      omega
    have hret_s6 : Contract.Returned e s6 := by
      refine ⟨hs6_pc0, hs6_sp0.trans hs5_sp, ?_, ?_⟩
      · intro i hi1 hi2
        have hne0 : (BitVec.ofNat 5 i) ≠ 0#5 := by
          intro h; have := congrArg BitVec.toNat h; simp [Nat.mod_eq_of_lt (by omega : i < 32)] at this; omega
        change s6.readReg64 (.gpr (BitVec.ofNat 5 i)) = s0.readReg64 (.gpr (BitVec.ofNat 5 i))
        rw [hs6_regs0, hs5_regs0 _ hne0, hs4_regs0, hs3_regs0,
          hs2_regs0 _ (by intro h; have := congrArg BitVec.toNat h; simp [Nat.mod_eq_of_lt (by omega : i < 32)] at this; omega),
          hs1_regs _ (by intro h; have := congrArg BitVec.toNat h; simp [Nat.mod_eq_of_lt (by omega : i < 32)] at this; omega)]
      · change s6.readReg64 (.gpr 18#5) = s0.readReg64 (.gpr 18#5)
        rw [hs6_regs0, hs5_regs0 _ (by decide), hs4_regs0, hs3_regs0,
          hs2_regs0 _ (by decide), hs1_regs _ (by decide)]
    have hmem_s6 : ∀ p, s6.mem.read8 p =
        (s0.mem.write64 (addr a.out) (BitVec.ofNat 64 (u64At m a.epoch + 5))).read8 p := fun p => by
      rw [hs6_mem0, hs5_mem, hs4_mem]
    have hstatus : (s6.readReg64 (argReg 0)).toNat = 0 := by
      change (s6.readReg64 (.gpr 0#5)).toNat = 0
      rw [hs6_regs0, hs5_x0]; rfl
    refine ⟨s6, evs, hwalk0, ?_, ?_, rfl, ?_, ?_, ?_, hreads_sub, hwrites_sub, hret_s6⟩
    · simpa using hevs_acc
    · unfold Contract.project
      rw [hstatus, hcalls, hstk]
      rfl
    · intro _; exact hmem_s6
    · intro hneg; simp at hneg
    · intro p hnw
      rw [hmem_s6 p, write64_read8_outside s0.mem a.out _ p hfit_o hnw, hadm.memory p]

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a hent ⟨hfix, hadm⟩
  by_cases hno : u64At m a.epoch + 5 < 2 ^ 64
  · obtain ⟨f, evs, hwalk, _, hproj, hlen, hmem_ok, _, _, hreads, hwrites, hret⟩ :=
      eval_fn e m a true (by simp [hno]) hent hfix hadm
    refine ⟨⟨f, Contract.project e f evs, evs, hwalk, rfl⟩, ?_⟩
    intro f' run' ⟨evs', hwalk', hproj'⟩
    obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk hwalk'
    rw [hproj', hproj]
    have hfit_o : Fits a.out 8 := hent.2.2.2.1
    refine ⟨?_, hret⟩
    refine
      { result := by
          dsimp only [spec]
          rw [result_no_overflow hno]
          refine ⟨rfl, hno, ?_⟩
          have hmem_fn : (fun p => f.mem.read8 p) =
              (fun p => (e.state.mem.write64 (addr a.out) (BitVec.ofNat 64 (u64At m a.epoch + 5))).read8 p) :=
            funext (hmem_ok rfl)
          rw [hmem_fn, ← read64_eq_u64At _ a.out hfit_o,
            write64_read64_eq e.state.mem (addr a.out) (BitVec.ofNat 64 (u64At m a.epoch + 5)),
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt hno]
        writes := fun p hp => Or.inl (hwrites p hp)
        reads := fun p hp => Or.inl (hreads p hp)
        unchanged := by
          intro p hnw _ _
          dsimp only
          rw [hmem_ok rfl p, write64_read8_outside e.state.mem a.out _ p hfit_o hnw, hadm.memory p]
        rollback := fun _ _ hst => False.elim hst
        noFailedEffects := fun _ => rfl
        calls := fun c hc => by simp at hc
        stack := Nat.zero_le _
        steps := by dsimp only [stepBound]; decide
        effects := rfl }
  · obtain ⟨f, evs, hwalk, _, hproj, hlen, _, hmem_ov, hunc, hreads, hwrites, hret⟩ :=
      eval_fn e m a false (by simp [hno]) hent hfix hadm
    refine ⟨⟨f, Contract.project e f evs, evs, hwalk, rfl⟩, ?_⟩
    intro f' run' ⟨evs', hwalk', hproj'⟩
    obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk hwalk'
    rw [hproj', hproj]
    refine ⟨?_, hret⟩
    refine
      { result := by
          dsimp only [spec]
          rw [result_overflow (by omega)]
          rfl
        writes := fun p hp => Or.inl (hwrites p hp)
        reads := fun p hp => Or.inl (hreads p hp)
        unchanged := fun p hnw _ _ => hunc p hnw
        rollback := fun _ _ hst => False.elim hst
        noFailedEffects := fun _ => rfl
        calls := fun c hc => by simp at hc
        stack := Nat.zero_le _
        steps := by dsimp only [stepBound]; decide
        effects := rfl }

private theorem dataBytes_eq_of_accesses (e₁ e₂ : Contract.Env) (write : Bool)
    (evs1 evs2 : List Contract.Event)
    (hacc : evs1.flatMap Contract.Event.accesses = evs2.flatMap Contract.Event.accesses)
    (hbase : e₁.base = e₂.base) (htb : e₁.textBytes = e₂.textBytes)
    (hsb : e₁.stackBytes = e₂.stackBytes) (hsp : e₁.state.sp = e₂.state.sp) :
    Contract.dataBytes e₁ write evs1 = Contract.dataBytes e₂ write evs2 := by
  unfold Contract.dataBytes
  rw [hacc]
  congr 1
  funext p
  have hs : decide (Contract.stack e₁ p) = decide (Contract.stack e₂ p) := by
    simp only [decide_eq_decide]; unfold Contract.stack; rw [hsp, hsb]
  have hi : decide (Contract.image e₁ p) = decide (Contract.image e₂ p) := by
    simp only [decide_eq_decide]; unfold Contract.image; rw [hbase, htb]
  rw [hs, hi]

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2 ⟨hfix1, hadm1⟩ ⟨hfix2, hadm2⟩ hpub hagree hex1 hex2
  have hfit_e : Fits a.epoch 8 := hent1.2.2.1
  unfold Fits at hfit_e
  have heq_ep : u64At m₁ a.epoch = u64At m₂ a.epoch := by
    have hm : ∀ i < 8, m₁ (addr (a.epoch + i)) = m₂ (addr (a.epoch + i)) := by
      intro i hi
      have hr : spec.readable m₁ a (addr (a.epoch + i)) := by
        simp [spec, readable, Within, addr, Nat.mod_eq_of_lt (by omega : a.epoch + i < 2 ^ 64)]
        omega
      exact hagree _ hr (fun h => h)
    have hm0 : m₁ (addr a.epoch) = m₂ (addr a.epoch) := by simpa using hm 0 (by omega)
    simp only [u64At, readLE, byteAt]
    rw [show a.epoch + 1 + 1 = a.epoch + 2 from rfl,
      show a.epoch + 2 + 1 = a.epoch + 3 from rfl,
      show a.epoch + 3 + 1 = a.epoch + 4 from rfl,
      show a.epoch + 4 + 1 = a.epoch + 5 from rfl,
      show a.epoch + 5 + 1 = a.epoch + 6 from rfl,
      show a.epoch + 6 + 1 = a.epoch + 7 from rfl,
      hm0, hm 1 (by omega), hm 2 (by omega), hm 3 (by omega),
      hm 4 (by omega), hm 5 (by omega), hm 6 (by omega), hm 7 (by omega)]
  rcases hex1 with ⟨evs1', hw1', rfl⟩
  rcases hex2 with ⟨evs2', hw2', rfl⟩
  obtain ⟨hbase, htb, _heoff, hsb, _hpc, hsp, _hreg⟩ := hpub
  by_cases hno : u64At m₁ a.epoch + 5 < 2 ^ 64
  · have hno2 : u64At m₂ a.epoch + 5 < 2 ^ 64 := by rw [← heq_ep]; exact hno
    obtain ⟨_f1', evs1, hwalk1, hev1, hproj1, _hlen1, _, _, _, _, _, _⟩ :=
      eval_fn e₁ m₁ a true (by simp [hno]) hent1 hfix1 hadm1
    obtain ⟨_f2', evs2, hwalk2, hev2, hproj2, _hlen2, _, _, _, _, _, _⟩ :=
      eval_fn e₂ m₂ a true (by simp [hno2]) hent2 hfix2 hadm2
    obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk1 hw1'
    obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk2 hw2'
    have hdb : ∀ b, Contract.dataBytes e₁ b evs1 = Contract.dataBytes e₂ b evs2 := fun b =>
      dataBytes_eq_of_accesses e₁ e₂ b evs1 evs2 (hev1.trans hev2.symm) hbase htb hsb hsp
    rw [hproj1, hproj2, hdb false, hdb true]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · have hno2 : ¬(u64At m₂ a.epoch + 5 < 2 ^ 64) := by rw [← heq_ep]; exact hno
    obtain ⟨_f1', evs1, hwalk1, hev1, hproj1, _hlen1, _, _, _, _, _, _⟩ :=
      eval_fn e₁ m₁ a false (by simp [hno]) hent1 hfix1 hadm1
    obtain ⟨_f2', evs2, hwalk2, hev2, hproj2, _hlen2, _, _, _, _, _, _⟩ :=
      eval_fn e₂ m₂ a false (by simp [hno2]) hent2 hfix2 hadm2
    obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk1 hw1'
    obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk2 hw2'
    have hdb : ∀ b, Contract.dataBytes e₁ b evs1 = Contract.dataBytes e₂ b evs2 := fun b =>
      dataBytes_eq_of_accesses e₁ e₂ b evs1 evs2 (hev1.trans hev2.symm) hbase htb hsb hsp
    rw [hproj1, hproj2, hdb false, hdb true]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let a : Args := ⟨.mainnet, 0x20000, 0x20100⟩
  let base : BitVec 64 := 0x1000#64
  let prog := Arm64.Program.ofWords base words0.toList
  let mem : Arm64.Memory :=
    { cells := fun p =>
        if h : base.toNat ≤ p.toNat ∧ p.toNat < base.toNat + prog.code.length then
          some (some Perm.rx, prog.code[p.toNat - base.toNat]'(by omega))
        else if 0x20000 ≤ p.toNat ∧ p.toNat < 0x20000 + 8 then
          some (some Perm.ro, 0#8)
        else if 0x20100 ≤ p.toNat ∧ p.toNat < 0x20100 + 8 then
          some (some Perm.rw, 0#8)
        else none }
  let regs0 : Arm64.RegFile :=
    ((Arm64.RegFile.empty.write 0#5 0x20000#64).write 1#5 0x20100#64)
  let s : Arm64.State :=
    { regs := regs0
      sp := 0x10000#64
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
  have hlen : prog.code.length = 32 := by decide
  have hloaded : prog.CodeLoaded mem := by
    rw [Arm64.Program.CodeLoaded]
    refine ⟨by decide, by rw [hlen]; decide, fun i hi => ?_⟩
    have hi32 : i < 32 := by rw [← hlen]; exact hi
    have hsub : (prog.base + BitVec.ofNat 64 i).toNat = 0x1000 + i := by
      change (base + BitVec.ofNat 64 i).toNat = 0x1000 + i
      have hb : base.toNat = 0x1000 := rfl
      rw [BitVec.toNat_add, hb, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 0x1000 + i < 2 ^ 64)]
    have hcond : base.toNat ≤ (prog.base + BitVec.ofNat 64 i).toNat ∧
        (prog.base + BitVec.ofNat 64 i).toNat < base.toNat + prog.code.length := by
      rw [hsub]; change 0x1000 ≤ 0x1000 + i ∧ 0x1000 + i < 0x1000 + prog.code.length; omega
    have hidx : (prog.base + BitVec.ofNat 64 i).toNat - base.toNat = i := by
      rw [hsub]; change 0x1000 + i - 0x1000 = i; omega
    have hcell : mem.cells (prog.base + BitVec.ofNat 64 i) = some (some Perm.rx, prog.code[i]) := by
      dsimp only [mem]
      simp only [hcond, and_self, ↓reduceDIte, hidx]
      rfl
    change mem.read8 (prog.base + BitVec.ofNat 64 i) = prog.code[i] ∧
      mem.perm (prog.base + BitVec.ofNat 64 i) = some Perm.rx ∧
      mem.isLazyFree (prog.base + BitVec.ofNat 64 i) = false
    simp only [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hcell]
    exact ⟨trivial, rfl, rfl⟩
  refine ⟨e, fun p => mem.read8 p, a, ?_, ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
  · refine ⟨by decide, by decide, by unfold Fits a; decide, by unfold Fits a; decide,
      by unfold Apart; dsimp only [a]; omega⟩
  · refine
      { loaded := hloaded
        placed := by rw [show e.textBytes = 32 from rfl]; decide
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
        spAligned := by decide
        stackBytes := rfl
        stackRoom := by decide
        stackApart := fun p hp => by simp [Contract.stack, e, s] at hp; omega
        dataApart := fun p hw hc => by
          change 0x20100 ≤ p.toNat ∧ p.toNat < 0x20100 + 8 at hw
          unfold Contract.image Within at hc
          dsimp only [e, base] at hc
          change 0x1000 ≤ p.toNat ∧ p.toNat < 0x1000 + 32 at hc
          omega
        stackPerm := fun p hp => by simp [Contract.stack, e, s] at hp; omega
        readPerm := fun p hp => by
          change 0x20000 ≤ p.toNat ∧ p.toNat < 0x20000 + 8 at hp
          have hnot_code : ¬(base.toNat ≤ p.toNat ∧ p.toNat < base.toNat + prog.code.length) := by
            rw [hlen]; change ¬(0x1000 ≤ p.toNat ∧ p.toNat < 0x1000 + 32); omega
          have hcell : mem.cells p = some (some Perm.ro, 0#8) := by
            dsimp only [mem]
            simp [hnot_code, hp]
          dsimp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
            Arm64.Memory.perm, Arm64.Memory.isLazyFree, e, s]
          rw [hcell]
          decide
        writePerm := fun p hp => by
          change 0x20100 ≤ p.toNat ∧ p.toNat < 0x20100 + 8 at hp
          have hnot_code : ¬(base.toNat ≤ p.toNat ∧ p.toNat < base.toNat + prog.code.length) := by
            rw [hlen]; change ¬(0x1000 ≤ p.toNat ∧ p.toNat < 0x1000 + 32); omega
          have hnot_ro : ¬(0x20000 ≤ p.toNat ∧ p.toNat < 0x20000 + 8) := by omega
          have hcell : mem.cells p = some (some Perm.rw, 0#8) := by
            dsimp only [mem]
            simp [hnot_code, hnot_ro, hp]
          dsimp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm,
            Arm64.Memory.allNoLazyFree, Arm64.Memory.perm, Arm64.Memory.isLazyFree, e, s]
          rw [hcell]
          decide }

end Lantern.Proofs.ARM64.lantern_compute_activation_exit_epoch

namespace Lantern.ARM64.lantern_compute_activation_exit_epoch

abbrev machine : Lantern.Contract.Machine Lantern.Reference.ComputeActivationExitEpoch.Args :=
  Lantern.Proofs.ARM64.lantern_compute_activation_exit_epoch.machine

abbrev stepBound : Lantern.Reference.Memory → Lantern.Reference.ComputeActivationExitEpoch.Args → Nat :=
  Lantern.Proofs.ARM64.lantern_compute_activation_exit_epoch.stepBound

theorem equal : Lantern.Reference.ComputeActivationExitEpoch.spec.Equal .arm64 stepBound machine :=
  Lantern.Proofs.ARM64.lantern_compute_activation_exit_epoch.equal

theorem publicTrace : Lantern.Reference.ComputeActivationExitEpoch.spec.PublicTrace machine :=
  Lantern.Proofs.ARM64.lantern_compute_activation_exit_epoch.publicTrace

theorem nonVacuity :
    ∃ e m a, Lantern.Reference.ComputeActivationExitEpoch.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.ARM64.lantern_compute_activation_exit_epoch.nonVacuity

end Lantern.ARM64.lantern_compute_activation_exit_epoch
