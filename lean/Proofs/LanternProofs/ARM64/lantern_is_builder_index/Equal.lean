import LanternReference.IsBuilderIndex
import LanternModels.ARM64.lantern_is_builder_indexImage
import LanternProofs.ARM64.Contract
import LanternProofs.ARM64.Helpers

/-!
Formal verification of `lantern_is_builder_index` on ARM64 (`Armv8.0-A`, AAPCS64),
covering all 7 guarantee groups of `ARCHITECTURE.md` section 8.
-/
namespace Lantern.Proofs.ARM64.lantern_is_builder_index

open Arm64
open Lantern.Models.ARM64
open Lantern.Models.ARM64.lantern_is_builder_index
open Lantern.Reference
open Lantern.Reference.IsBuilderIndex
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

/-! ## Concrete instructions & decodes -/

private def i0 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 9#5) (.Offset (.gpr 0#5) 0#64)
private def i1 : Arm64.Instr := .logicalImm .W64 .ANDS .xzr (.gpr 9#5) 0x10000000000#64
private def i2 : Arm64.Instr := .condSelect .W64 .CSINC (.gpr 9#5) .xzr .xzr .EQ
private def i3 : Arm64.Instr := .str .X64 (.gpr 9#5) (.Offset (.gpr 1#5) 0#64)
private def i4 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0
private def i5 : Arm64.Instr := .ret (.gpr 30#5)

private theorem dec0 : Arm64.decode words0[0] = some i0 := by decide
private theorem dec1 : Arm64.decode words0[1] = some i1 := by decide
private theorem dec2 : Arm64.decode words0[2] = some i2 := by decide
private theorem dec3 : Arm64.decode words0[3] = some i3 := by decide
private theorem dec4 : Arm64.decode words0[4] = some i4 := by decide
private theorem dec5 : Arm64.decode words0[5] = some i5 := by decide

/-! ## Memory & permission helpers -/

private theorem addr_add_nat (a k : Nat) (hfit : a + k < 2 ^ 64) :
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
          calc 2 ^ 8 * (x % 2 ^ (k - 8)) + y < 2 ^ 8 * (x % 2 ^ (k - 8)) + 2 ^ 8 := by omega
            _ = 2 ^ 8 * (x % 2 ^ (k - 8) + 1) := by rw [Nat.mul_add, Nat.mul_one]
            _ ≤ 2 ^ 8 * 2 ^ (k - 8) := Nat.mul_le_mul_left _ hm
            _ = 2 ^ k := h8k.symm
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
    show a + 6 + 1 = a + 7 from rfl,
    show BitVec.ofNat 64 a = BitVec.ofNat 64 (a + 0) from rfl,
    hor _ _ hb6, hor _ _ hb5, hor _ _ hb4, hor _ _ hb3,
    hor _ _ hb2, hor _ _ hb1, hor _ _ hb0]
  omega

private theorem read64_eq_ofNat_u64At (m : Arm64.Memory) (a : Nat) (hfit : Fits a 8) :
    m.read64 (addr a) = BitVec.ofNat 64 (u64At m.read8 a) := by
  apply BitVec.eq_of_toNat_eq
  rw [read64_eq_u64At m a hfit, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (u64At_lt m.read8 a)]

private theorem write64_holdsU64 (m : Arm64.Memory) (a : Nat) (v : BitVec 64) (hfit : Fits a 8) :
    HoldsU64 (m.write64 (addr a) v).read8 a v.toNat := by
  refine ⟨v.isLt, ?_⟩
  have hread : ∀ k : Nat, k < 8 →
      (byteAt (m.write64 (addr a) v).read8 (a + k)).toNat = (v.toNat / 256 ^ k) % 256 := by
    intro k hk
    unfold byteAt
    have hadd : addr (a + k) = addr a + BitVec.ofNat 64 k :=
      (addr_add_nat a k (by unfold Fits at hfit; omega)).symm
    change ((m.write64 (addr a) v).read8 (addr (a + k))).toNat = _
    rw [hadd, write64_read8_at m (addr a) v k hk]
    simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow, show (2 ^ (8 * k) : Nat) = 256 ^ k by
      rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul]]
  have h0 : (byteAt (m.write64 (addr a) v).read8 a).toNat = (v.toNat / 256 ^ 0) % 256 := by
    simpa using hread 0 (by omega)
  have h1 := hread 1 (by omega); have h2 := hread 2 (by omega)
  have h3 := hread 3 (by omega); have h4 := hread 4 (by omega)
  have h5 := hread 5 (by omega); have h6 := hread 6 (by omega)
  have h7 := hread 7 (by omega)
  have hv := v.isLt
  unfold u64At
  simp only [readLE]
  rw [show a + 1 + 1 = a + 2 from rfl, show a + 2 + 1 = a + 3 from rfl,
    show a + 3 + 1 = a + 4 from rfl, show a + 4 + 1 = a + 5 from rfl,
    show a + 5 + 1 = a + 6 from rfl, show a + 6 + 1 = a + 7 from rfl,
    h0, h1, h2, h3, h4, h5, h6, h7]
  omega

/-! ## Step lemmas -/

private theorem step_i1 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i1 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) ∧
    ConditionHolds .EQ s'.pstate =
      decide ((s.readReg64 (.gpr 9#5) &&& 0x10000000000#64) = 0#64) := by
  simp only [Arm64.Program.evalInst, i1, Arm64.execInstWithSvc, execLogicalImm,
    evalLogical, Arm64.State.advancePC, Arm64.State.setPState, Arm64.State.writeReg,
    Arm64.State.writeReg64]
  refine ⟨rfl, rfl, rfl, rfl, fun _ => rfl, ?_⟩
  simp only [ConditionHolds, Arm64.State.readReg]
  by_cases h : s.readReg64 (.gpr 9#5) &&& 0x10000000000#64 = 0#64
  · simp [h]
  · simp [h]

private theorem step_i2 (prog : Arm64.Program) (s : Arm64.State) (b : Bool)
    (heq : ConditionHolds .EQ s.pstate = !b) :
    let s' := prog.evalInst i2 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr 9#5) = (if b then 1#64 else 0#64) ∧
    (∀ k : BitVec 5, k ≠ 9#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  simp only [Arm64.Program.evalInst, i2, Arm64.execInstWithSvc, execCondSelect,
    Arm64.State.writeReg, Arm64.State.advancePC, heq]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  change (s.writeReg64 (.gpr 9#5) _).readReg64 (.gpr 9#5) = _
  rw [writeReg64_readReg64_same _ _ (by decide)]
  cases b <;> simp [Arm64.State.readReg, Arm64.State.readReg64]

private theorem step_i3 (prog : Arm64.Program) (s : Arm64.State) (dst v : BitVec 64)
    (hx1 : s.readReg64 (.gpr 1#5) = dst) (hx9 : s.readReg64 (.gpr 9#5) = v)
    (hcan : s.mem.canWrite dst 8 = true) :
    let s' := prog.evalInst i3 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem.write64 dst v ∧
    s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  simp only [Arm64.Program.evalInst, i3, Arm64.execInstWithSvc, execStr, checkAddrSPAligned,
    checkRegSPAligned, evalAddrMode, AddrMode.baseReg, Arm64.MemWidth.bytes,
    Arm64.Memory.writeSized, hx1, BitVec.add_zero, hcan, hx9,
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
  change (s.writeReg64 (.gpr 0#5) 0#64).readReg64 (.gpr 0#5) = 0#64
  exact writeReg64_readReg64_same _ _ (by decide) _

private theorem step_i5 (prog : Arm64.Program) (s : Arm64.State) (target : BitVec 64)
    (hx30 : s.readReg64 (.gpr 30#5) = target) :
    let s' := prog.evalInst i5 s
    s'.pc = target ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  simp only [Arm64.Program.evalInst, i5, Arm64.execInstWithSvc, hx30, Arm64.State.setPC]
  exact ⟨trivial, trivial, trivial, trivial, fun _ => rfl⟩

/-! ## Symbolic evaluation -/

private theorem eval_fn (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hentry : spec.entry m a) (hfix : fixEnv e)
    (hadm : Contract.Admissible (argsList a) (spec.stackBound .arm64 m a)
      (spec.readable m a) (spec.writable m a) e m) :
    ∃ f evs,
      DWalk e.prog e.mkEvent 0 e.state f evs ∧
      evs.flatMap Event.accesses =
        [⟨false, addr a.validator_index, 8⟩, ⟨true, addr a.out, 8⟩] ∧
      Contract.project e f evs =
        { status := 0
          after := fun p => f.mem.read8 p
          reads := Contract.dataBytes e false evs
          writes := Contract.dataBytes e true evs
          calls := []
          effects := []
          stack := 0
          steps := 6 } ∧
      evs.length = 6 ∧
      (∀ p, f.mem.read8 p =
        (e.state.mem.write64 (addr a.out) (if ref m a then 1#64 else 0#64)).read8 p) ∧
      (∀ p, ¬spec.writable m a p → f.mem.read8 p = m p) ∧
      (∀ p ∈ Contract.dataBytes e false evs, spec.readable m a p) ∧
      (∀ p ∈ Contract.dataBytes e true evs, spec.writable m a p) ∧
      Contract.Returned e f := by
  obtain ⟨hprog, hbytes, hoff0, hmkEv⟩ := hfix
  obtain ⟨_, _, hfit_v, hfit_o, _⟩ := hentry
  unfold Fits at hfit_v hfit_o
  have hload := hadm.loaded
  have hrun0 := hadm.running
  have hpc0 : e.state.pc = e.base := by
    rw [hadm.pc, hoff0]; simp
  let s0 := e.state
  have hx0 : s0.readReg64 (.gpr 0#5) = addr a.validator_index := by
    have h := hadm.argRegs 0 (by simp [argsList])
    simpa [argReg, argsList, addr] using h
  have hx1 : s0.readReg64 (.gpr 1#5) = addr a.out := by
    have h := hadm.argRegs 1 (by simp [argsList])
    simpa [argReg, argsList, addr] using h
  have hcanR_v : s0.mem.canRead (addr a.validator_index) 8 = true := by
    apply canRead_of_pointwise
    intro j hj
    apply hadm.readPerm
    unfold spec readable Within
    rw [addr_add_nat a.validator_index j (by omega)]
    simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.validator_index + j < 2 ^ 64)]
    omega
  have hcanW_out : s0.mem.canWrite (addr a.out) 8 = true := by
    apply canWrite_of_pointwise
    intro j hj
    apply (hadm.writePerm _ _).2
    unfold spec writable Within
    rw [addr_add_nat a.out j (by omega)]
    simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.out + j < 2 ^ 64)]
    omega
  -- Step 0: ldr x9, [x0]
  have hfetch0 : e.prog.fetchMem s0.mem s0.pc = some i0 := by
    rw [← dec0, hpc0, hprog]
    simpa using fetch_word_at e.base words0 s0.mem (by rw [← hprog]; exact hload) ⟨0, by decide⟩
  let s1 := e.prog.evalInst i0 s0
  have hs1 : s1 = (s0.writeReg64 (.gpr 9#5) (s0.mem.read64 (addr a.validator_index))).advancePC := by
    change Arm64.execInstWithSvc (Arm64.evalSvc e.prog.svc) i0 s0 = _
    simp only [i0, Arm64.execInstWithSvc, execLdr, checkAddrSPAligned,
      checkRegSPAligned, evalAddrMode, AddrMode.baseReg, Arm64.State.writeReg,
      Arm64.MemWidth.bytes, Arm64.Memory.readSized, hx0, BitVec.add_zero, hcanR_v,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * 1) := by
    rw [hs1]; change (s0.writeReg64 (.gpr 9#5) _).pc + 4#64 = _; change s0.pc + 4#64 = _
    rw [hpc0]
  have hs1_mem : s1.mem = s0.mem := by rw [hs1]; rfl
  have hs1_run : s1.status = .Running := by rw [hs1]; exact hrun0
  have hs1_sp : s1.sp = s0.sp := by rw [hs1]; rfl
  have hs1_x9 : s1.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (u64At m a.validator_index) := by
    rw [hs1]; change (s0.writeReg64 (.gpr 9#5) _).readReg64 (.gpr 9#5) = _
    rw [writeReg64_readReg64_same _ _ (by decide)]
    rw [read64_eq_ofNat_u64At s0.mem a.validator_index hfit_v]
    congr 2; funext p; exact hadm.memory p
  have hs1_regs_ne : ∀ k : BitVec 5, k ≠ 9#5 → s1.readReg64 (.gpr k) = s0.readReg64 (.gpr k) := by
    intro k hk; rw [hs1]; exact writeReg64_readReg64_diff _ _ _ _ hk
  -- Step 1: tst x9, #0x10000000000
  have hfetch1 : e.prog.fetchMem s1.mem s1.pc = some i1 := by
    rw [← dec1, hs1_pc, hs1_mem, hprog]
    exact fetch_word_at e.base words0 s0.mem (by rw [← hprog]; exact hload) ⟨1, by decide⟩
  let s2 := e.prog.evalInst i1 s1
  obtain ⟨hs2_pc0, hs2_mem0, hs2_run0, hs2_sp0, hs2_regs, hs2_eq0⟩ := step_i1 e.prog s1
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * 2) := by
    dsimp only [s2]; rw [hs2_pc0, hs1_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs2_mem : s2.mem = s0.mem := by dsimp only [s2]; rw [hs2_mem0, hs1_mem]
  have hs2_run : s2.status = .Running := by dsimp only [s2]; rw [hs2_run0, hs1_run]
  have hs2_sp : s2.sp = s0.sp := by dsimp only [s2]; rw [hs2_sp0, hs1_sp]
  have hs2_eq : ConditionHolds .EQ s2.pstate = !(ref m a) := by
    dsimp only [s2]
    rw [hs2_eq0, hs1_x9, ref_eq_mask]
    cases h : BitVec.ofNat 64 (u64At m a.validator_index) &&& 0x10000000000#64 == 0#64
    · have hne : BitVec.ofNat 64 (u64At m a.validator_index) &&& 0x10000000000#64 ≠ 0#64 := by
        simpa [beq_iff_eq] using h
      simp [hne]
    · have heq : BitVec.ofNat 64 (u64At m a.validator_index) &&& 0x10000000000#64 = 0#64 := by
        simpa [beq_iff_eq] using h
      simp [heq]
  -- Step 2: cset x9, ne
  have hfetch2 : e.prog.fetchMem s2.mem s2.pc = some i2 := by
    rw [← dec2, hs2_pc, hs2_mem, hprog]
    exact fetch_word_at e.base words0 s0.mem (by rw [← hprog]; exact hload) ⟨2, by decide⟩
  let s3 := e.prog.evalInst i2 s2
  obtain ⟨hs3_pc0, hs3_mem0, hs3_run0, hs3_sp0, hs3_x9, hs3_regs_ne0⟩ :=
    step_i2 e.prog s2 (ref m a) hs2_eq
  have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (4 * 3) := by
    dsimp only [s3]; rw [hs3_pc0, hs2_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs3_mem : s3.mem = s0.mem := by dsimp only [s3]; rw [hs3_mem0, hs2_mem]
  have hs3_run : s3.status = .Running := by dsimp only [s3]; rw [hs3_run0, hs2_run]
  have hs3_sp : s3.sp = s0.sp := by dsimp only [s3]; rw [hs3_sp0, hs2_sp]
  have hs3_regs_ne : ∀ k : BitVec 5, k ≠ 9#5 → s3.readReg64 (.gpr k) = s0.readReg64 (.gpr k) := by
    intro k hk
    dsimp only [s3]
    rw [hs3_regs_ne0 k hk, show s2.readReg64 (.gpr k) = s1.readReg64 (.gpr k) from hs2_regs k,
      hs1_regs_ne k hk]
  have hs3_x1 : s3.readReg64 (.gpr 1#5) = addr a.out := by
    rw [hs3_regs_ne 1#5 (by decide), hx1]
  -- Step 3: str x9, [x1]
  have hfetch3 : e.prog.fetchMem s3.mem s3.pc = some i3 := by
    rw [← dec3, hs3_pc, hs3_mem, hprog]
    exact fetch_word_at e.base words0 s0.mem (by rw [← hprog]; exact hload) ⟨3, by decide⟩
  let s4 := e.prog.evalInst i3 s3
  have hcanW_out3 : s3.mem.canWrite (addr a.out) 8 = true := by rw [hs3_mem]; exact hcanW_out
  obtain ⟨hs4_pc0, hs4_mem0, hs4_run0, hs4_sp0, hs4_regs0⟩ :=
    step_i3 e.prog s3 (addr a.out) (if ref m a then 1#64 else 0#64) hs3_x1 hs3_x9 hcanW_out3
  have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (4 * 4) := by
    dsimp only [s4]; rw [hs4_pc0, hs3_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs4_mem : s4.mem = s0.mem.write64 (addr a.out) (if ref m a then 1#64 else 0#64) := by
    dsimp only [s4]; rw [hs4_mem0, hs3_mem]
  have hs4_run : s4.status = .Running := by dsimp only [s4]; rw [hs4_run0, hs3_run]
  have hs4_sp : s4.sp = s0.sp := by dsimp only [s4]; rw [hs4_sp0, hs3_sp]
  have hs4_regs : ∀ k : BitVec 5, s4.readReg64 (.gpr k) = s3.readReg64 (.gpr k) := fun k => by
    dsimp only [s4]; exact hs4_regs0 k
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
        rw [hprog, hbytes]
        simpa [Array.length_toList] using
          (by rw [ofWords_code_length]; rfl :
            (Arm64.Program.ofWords e.base words0.toList).code.length = bytes0.size)
      have hbase_eq : e.prog.base = e.base := by rw [hprog]; rfl
      have hfit_code : e.base.toNat + e.textBytes ≤ 2 ^ 64 := by
        rw [← hlen, ← hbase_eq]; exact hload'.2.1
      have hidx_lt : idx < e.textBytes := by rw [← hlen]; exact hidx
      rw [hp, BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : e.base.toNat + idx < 2 ^ 64)]
      exact ⟨Nat.le_add_right _ _, by omega⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [write64_read8_outside s0.mem a.out _ _ hfit_o hnot]; exact hcl.1
    · rw [write64_perm]; exact hcl.2.1
    · exact write64_isLazyFree s0.mem _ _ _ hcl.2.2
  -- Step 4: mov x0, #0
  have hfetch4 : e.prog.fetchMem s4.mem s4.pc = some i4 := by
    rw [← dec4, hs4_pc, hprog]
    exact fetch_word_at e.base words0 s4.mem (by rw [← hprog]; exact hs4_loaded) ⟨4, by decide⟩
  let s5 := e.prog.evalInst i4 s4
  obtain ⟨hs5_pc0, hs5_mem0, hs5_run0, hs5_sp0, hs5_x00, hs5_regs_ne0⟩ := step_i4 e.prog s4
  have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (4 * 5) := by
    dsimp only [s5]; rw [hs5_pc0, hs4_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs5_mem : s5.mem = s4.mem := by dsimp only [s5]; exact hs5_mem0
  have hs5_run : s5.status = .Running := by dsimp only [s5]; rw [hs5_run0, hs4_run]
  have hs5_sp : s5.sp = s0.sp := by dsimp only [s5]; rw [hs5_sp0, hs4_sp]
  have hs5_x0 : s5.readReg64 (.gpr 0#5) = 0#64 := by dsimp only [s5]; exact hs5_x00
  have hs5_regs_ne : ∀ k : BitVec 5, k ≠ 0#5 → s5.readReg64 (.gpr k) = s4.readReg64 (.gpr k) :=
    fun k hk => by dsimp only [s5]; exact hs5_regs_ne0 k hk
  -- Step 5: ret
  have hfetch5 : e.prog.fetchMem s5.mem s5.pc = some i5 := by
    rw [← dec5, hs5_pc, hs5_mem, hprog]
    exact fetch_word_at e.base words0 s4.mem (by rw [← hprog]; exact hs4_loaded) ⟨5, by decide⟩
  let s6 := e.prog.evalInst i5 s5
  have hs5_x30 : s5.readReg64 (.gpr 30#5) = ret e := by
    rw [hs5_regs_ne 30#5 (by decide), hs4_regs, hs3_regs_ne 30#5 (by decide)]
    rfl
  obtain ⟨hs6_pc, hs6_mem0, hs6_run0, hs6_sp0, hs6_regs0⟩ := step_i5 e.prog s5 (ret e) hs5_x30
  have hs6_mem : s6.mem = s5.mem := by dsimp only [s6]; exact hs6_mem0
  have hs6_run : s6.status = .Running := by dsimp only [s6]; rw [hs6_run0, hs5_run]
  have hs6_sp : s6.sp = s0.sp := by dsimp only [s6]; rw [hs6_sp0, hs5_sp]
  have hs6_regs : ∀ k : BitVec 5, s6.readReg64 (.gpr k) = s5.readReg64 (.gpr k) := fun k => by
    dsimp only [s6]; exact hs6_regs0 k
  -- Assemble DWalk
  let evs : List Event :=
    [mkEv i0 s0, mkEv i1 s1, mkEv i2 s2, mkEv i3 s3, mkEv i4 s4, mkEv i5 s5]
  have hwalk : DWalk e.prog e.mkEvent 0 e.state s6 evs := by
    rw [hmkEv]
    refine dwalk_flat_step hrun0 hfetch0 rfl rfl ?_
    refine dwalk_flat_step hs1_run hfetch1 rfl rfl ?_
    refine dwalk_flat_step hs2_run hfetch2 rfl rfl ?_
    refine dwalk_flat_step hs3_run hfetch3 rfl rfl ?_
    refine dwalk_flat_step hs4_run hfetch4 rfl rfl ?_
    exact DWalk.last hs5_run hfetch5 rfl hs6_run
  have hevs_acc : evs.flatMap Event.accesses =
      [⟨false, addr a.validator_index, 8⟩, ⟨true, addr a.out, 8⟩] := by
    simp only [evs, mkEv, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      dataAccesses, i0, i1, i2, i3, i4, i5,
      evalAddrMode, Arm64.MemWidth.bytes, s0, hx0, hs3_x1,
      BitVec.add_zero, List.cons_append, List.nil_append]
  have hreads : ∀ p ∈ Contract.dataBytes e false evs, spec.readable m a p := by
    intro p hp
    unfold Contract.dataBytes at hp
    rw [hevs_acc] at hp
    simp only [List.mem_filter, List.mem_flatMap] at hp
    rcases hp with ⟨⟨d, hd, haddr⟩, _⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with ⟨rfl | rfl, hwr⟩
    · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at haddr
      rcases haddr with ⟨j, hj, rfl⟩
      unfold spec readable Within
      rw [addr_add_nat a.validator_index j (by omega)]
      simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.validator_index + j < 2 ^ 64)]
      omega
    · simp at hwr
  have hwrites : ∀ p ∈ Contract.dataBytes e true evs, spec.writable m a p := by
    intro p hp
    unfold Contract.dataBytes at hp
    rw [hevs_acc] at hp
    simp only [List.mem_filter, List.mem_flatMap] at hp
    rcases hp with ⟨⟨d, hd, haddr⟩, _⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with ⟨rfl | rfl, hwr⟩
    · simp at hwr
    · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at haddr
      rcases haddr with ⟨j, hj, rfl⟩
      unfold spec writable Within
      rw [addr_add_nat a.out j (by omega)]
      simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.out + j < 2 ^ 64)]
      omega
  have hsp_all : ∀ ev ∈ evs, ev.low = e.state.sp := by
    intro ev hev
    simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [mkEv, s0, hs1_sp, hs2_sp, hs3_sp, hs4_sp, hs5_sp]
  have hncall_all : ∀ ev ∈ evs, ev.target = none := by
    intro ev hev
    simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [mkEv, isCall, i0, i1, i2, i3, i4, i5]
  have hproj : Contract.project e s6 evs =
      { status := 0
        after := fun p => s6.mem.read8 p
        reads := Contract.dataBytes e false evs
        writes := Contract.dataBytes e true evs
        calls := []
        effects := []
        stack := 0
        steps := 6 } := by
    unfold Contract.project
    have hst : (s6.readReg64 (argReg 0)).toNat = 0 := by
      change (s6.readReg64 (.gpr 0#5)).toNat = 0
      rw [hs6_regs, hs5_x0]; rfl
    have hcalls : Contract.calls e evs = [] := calls_eq_nil_of_all e evs hncall_all
    have hstk : Contract.stackUse e evs = 0 := stackUse_eq_zero_of_sp e evs hsp_all
    rw [hst, hcalls, hstk]
    rfl
  have hmem_eq : ∀ p, s6.mem.read8 p =
      (e.state.mem.write64 (addr a.out) (if ref m a then 1#64 else 0#64)).read8 p := by
    intro p; rw [hs6_mem, hs5_mem, hs4_mem]
  have hunch : ∀ p, ¬spec.writable m a p → s6.mem.read8 p = m p := by
    intro p hnw
    rw [hmem_eq p, write64_read8_outside e.state.mem a.out _ p hfit_o hnw]
    exact hadm.memory p
  have hret : Contract.Returned e s6 := by
    refine ⟨hs6_pc, hs6_sp, ?_, ?_⟩
    · intro k hk1 hk2
      have hk0 : BitVec.ofNat 5 k ≠ 0#5 := by
        intro h; have := congrArg BitVec.toNat h; simp [Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
      have hk9 : BitVec.ofNat 5 k ≠ 9#5 := by
        intro h; have := congrArg BitVec.toNat h; simp [Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
      change s6.readReg64 (.gpr (BitVec.ofNat 5 k)) = e.state.readReg64 (.gpr (BitVec.ofNat 5 k))
      rw [hs6_regs, hs5_regs_ne _ hk0, hs4_regs, hs3_regs_ne _ hk9]
    · change s6.readReg64 (.gpr 18#5) = e.state.readReg64 (.gpr 18#5)
      rw [hs6_regs, hs5_regs_ne 18#5 (by decide), hs4_regs, hs3_regs_ne 18#5 (by decide)]
  exact ⟨s6, evs, hwalk, hevs_acc, hproj, rfl, hmem_eq, hunch, hreads, hwrites, hret⟩

/-! ## `equal`, `publicTrace`, and `nonVacuity` -/

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a hent ⟨hfix, hadm⟩
  obtain ⟨f, evs, hwalk, _, hproj, hlen, hmem_eq, hunch, hreads, hwrites, hret⟩ :=
    eval_fn e m a hent hfix hadm
  refine ⟨⟨f, Contract.project e f evs, ⟨evs, hwalk, rfl⟩⟩, ?_⟩
  rintro f' run' ⟨evs', hwalk', rfl⟩
  obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk hwalk'
  rw [hproj]
  refine ⟨?_, hret⟩
  refine
    { result := ⟨rfl, ?_⟩
      writes := fun p hp => Or.inl (hwrites p hp)
      reads := fun p hp => Or.inl (hreads p hp)
      unchanged := fun p hnw _ _ => hunch p hnw
      rollback := fun h => absurd rfl h
      noFailedEffects := fun h => absurd rfl h
      calls := fun c hc => by simp at hc
      stack := by simp [spec]
      steps := by simp [stepBound]
      effects := rfl }
  have hf : f.mem.read8 = (e.state.mem.write64 (addr a.out) (if ref m a then 1#64 else 0#64)).read8 :=
    funext hmem_eq
  rw [hf]
  have hval : (if ref m a then (1#64 : BitVec 64) else 0#64).toNat = (if ref m a then 1 else 0) := by
    cases ref m a <;> decide
  rw [← hval]
  exact write64_holdsU64 e.state.mem a.out _ hent.2.2.2.1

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
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2 ⟨hfix1, hadm1⟩ ⟨hfix2, hadm2⟩
    hpub _hagree hex1 hex2
  obtain ⟨_f1', evs1, hwalk1, hacc1, hproj1, hlen1, _, _, _, _, _⟩ := eval_fn e₁ m₁ a hent1 hfix1 hadm1
  obtain ⟨_f2', evs2, hwalk2, hacc2, hproj2, hlen2, _, _, _, _, _⟩ := eval_fn e₂ m₂ a hent2 hfix2 hadm2
  rcases hex1 with ⟨evs1', hwalk1', rfl⟩
  rcases hex2 with ⟨evs2', hwalk2', rfl⟩
  obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk1 hwalk1'
  obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk2 hwalk2'
  rw [hproj1, hproj2]
  obtain ⟨hbase, htext, _hoff, hsb, _hpc, hsp, _hreg⟩ := hpub
  have hdb : ∀ (b : Bool),
      Contract.dataBytes e₁ b evs1 = Contract.dataBytes e₂ b evs2 := by
    intro b
    exact dataBytes_eq_of_accesses e₁ e₂ b evs1 evs2 (hacc1.trans hacc2.symm) hbase htext hsb hsp
  exact ⟨hdb false, hdb true, rfl, rfl, rfl⟩

private theorem words0_len : (Arm64.Program.ofWords 0x1000#64 words0.toList).code.length = 24 := by
  decide

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let base : BitVec 64 := 0x1000#64
  let prog := Arm64.Program.ofWords base words0.toList
  have hlen : prog.code.length = 24 := by
    change (Arm64.Program.ofWords base words0.toList).code.length = 24
    simpa [prog] using words0_len
  let mem : Arm64.Memory :=
    { cells := fun p =>
        if h : base.toNat ≤ p.toNat ∧ p.toNat < base.toNat + prog.code.length then
          some (some Perm.rx, prog.code[p.toNat - base.toNat]'(by omega))
        else if (0x20000 ≤ p.toNat ∧ p.toNat < 0x20008) then
          some (some Perm.ro, 0#8)
        else if (0x20100 ≤ p.toNat ∧ p.toNat < 0x20108) then
          some (some Perm.rw, 0#8)
        else none }
  let regs0 : Arm64.RegFile :=
    (((Arm64.RegFile.empty.write 0#5 0x20000#64).write 1#5 0x20100#64).write 30#5 0x500000#64)
  let s : Arm64.State :=
    { regs := regs0
      sp := 0x400000#64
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
  let a : Args := ⟨0x20000, 0x20100⟩
  have hloaded : prog.CodeLoaded mem := by
    rw [Arm64.Program.CodeLoaded]
    refine ⟨by decide, by rw [hlen]; decide, fun i hi => ?_⟩
    have hi24 : i < 24 := by rw [hlen] at hi; exact hi
    have hsub : (prog.base + BitVec.ofNat 64 i).toNat = 0x1000 + i := by
      change (0x1000#64 + BitVec.ofNat 64 i).toNat = 0x1000 + i
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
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
      by unfold Apart a; left; decide⟩
  · refine
      { loaded := hloaded
        placed := by dsimp only [e, base]; decide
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
        spAligned := by dsimp only [e, s]; decide
        stackBytes := rfl
        stackRoom := by dsimp only [e, s, spec, stackBound]; decide
        stackApart := fun p hp => by simp [Contract.stack, e, s] at hp; omega
        dataApart := fun p hw hc => by
          change 0x20100 ≤ p.toNat ∧ p.toNat < 0x20100 + 8 at hw
          unfold Contract.image Within at hc
          dsimp only [e, base] at hc
          change 0x1000 ≤ p.toNat ∧ p.toNat < 0x1000 + 24 at hc
          omega
        stackPerm := fun p hp => by simp [Contract.stack, e, s] at hp; omega
        readPerm := fun p hp => by
          change 0x20000 ≤ p.toNat ∧ p.toNat < 0x20008 at hp
          have hnot_code : ¬(base.toNat ≤ p.toNat ∧ p.toNat < base.toNat + prog.code.length) := by
            rw [hlen]; change ¬(0x1000 ≤ p.toNat ∧ p.toNat < 0x1000 + 24); omega
          have hcell : mem.cells p = some (some Perm.ro, 0#8) := by
            dsimp only [mem]
            simp only [hnot_code, ↓reduceDIte, hp, and_self, ↓reduceIte]
          dsimp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
            Arm64.Memory.perm, Arm64.Memory.isLazyFree, e, s]
          rw [hcell]
          decide
        writePerm := fun p hp => by
          change 0x20100 ≤ p.toNat ∧ p.toNat < 0x20108 at hp
          have hnot_code : ¬(base.toNat ≤ p.toNat ∧ p.toNat < base.toNat + prog.code.length) := by
            rw [hlen]; change ¬(0x1000 ≤ p.toNat ∧ p.toNat < 0x1000 + 24); omega
          have hnot_ro : ¬(0x20000 ≤ p.toNat ∧ p.toNat < 0x20008) := by omega
          have hcell : mem.cells p = some (some Perm.rw, 0#8) := by
            dsimp only [mem]
            simp only [hnot_code, ↓reduceDIte, hnot_ro, ↓reduceIte, hp, and_self]
          dsimp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm,
            Arm64.Memory.allNoLazyFree, Arm64.Memory.perm, Arm64.Memory.isLazyFree, e, s]
          rw [hcell]
          decide }

end Lantern.Proofs.ARM64.lantern_is_builder_index

namespace Lantern.ARM64.lantern_is_builder_index

abbrev machine : Lantern.Contract.Machine Lantern.Reference.IsBuilderIndex.Args :=
  Lantern.Proofs.ARM64.lantern_is_builder_index.machine

abbrev stepBound : Lantern.Reference.Memory → Lantern.Reference.IsBuilderIndex.Args → Nat :=
  Lantern.Proofs.ARM64.lantern_is_builder_index.stepBound

theorem equal : Lantern.Reference.IsBuilderIndex.spec.Equal .arm64 stepBound machine :=
  Lantern.Proofs.ARM64.lantern_is_builder_index.equal

theorem publicTrace : Lantern.Reference.IsBuilderIndex.spec.PublicTrace machine :=
  Lantern.Proofs.ARM64.lantern_is_builder_index.publicTrace

theorem nonVacuity :
    ∃ e m a, Lantern.Reference.IsBuilderIndex.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.ARM64.lantern_is_builder_index.nonVacuity

end Lantern.ARM64.lantern_is_builder_index
