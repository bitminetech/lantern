import LanternReference.IsSlashableValidator
import LanternModels.ARM64.lantern_is_slashable_validatorImage
import LanternProofs.ARM64.Contract
import LanternProofs.ARM64.Helpers

/-!
Formal verification of `lantern_is_slashable_validator` on ARM64 (`Armv8.0-A`, AAPCS64),
covering all 7 guarantee groups of `ARCHITECTURE.md` section 8 across all 8 forks and
both presets (`mainnet`, `minimal`).
-/
namespace Lantern.Proofs.ARM64.lantern_is_slashable_validator

open Arm64
open Lantern.Models.ARM64
open Lantern.Models.ARM64.lantern_is_slashable_validator
open Lantern.Reference
open Lantern.Reference.IsSlashableValidator
open Lantern.Contract
open Lantern.Proofs.ARM64.Contract
open Lantern.Proofs.ARM64.Helpers

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 12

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

private def i0  : Arm64.Instr := .ldr .W64 .X64 false (.gpr 3#5) (.Offset (.gpr 1#5) 0#64)
private def i1  : Arm64.Instr := .ldr .W32 .B8 false (.gpr 4#5) (.Offset (.gpr 0#5) 0x58#64)
private def i2  : Arm64.Instr := .ldr .W64 .X64 false (.gpr 5#5) (.Offset (.gpr 0#5) 0x68#64)
private def i3  : Arm64.Instr := .ldr .W64 .X64 false (.gpr 6#5) (.Offset (.gpr 0#5) 0x78#64)
private def i4  : Arm64.Instr := .addSubShift .W64 .SUBS .xzr (.gpr 5#5) (.gpr 3#5) .LSL 0
private def i5  : Arm64.Instr := .condCompareReg .W64 true (.gpr 3#5) (.gpr 6#5) 2#4 .LS
private def i6  : Arm64.Instr := .condSelect .W64 .CSINC (.gpr 7#5) .xzr .xzr .CS
private def i7  : Arm64.Instr := .addSubImm .W32 .SUBS .xzr (.gpr 4#5) 0#12 false
private def i8  : Arm64.Instr := .condSelect .W64 .CSEL (.gpr 7#5) (.gpr 7#5) .xzr .EQ
private def i9  : Arm64.Instr := .str .X64 (.gpr 7#5) (.Offset (.gpr 2#5) 0#64)
private def i10 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0
private def i11 : Arm64.Instr := .ret (.gpr 30#5)

private theorem dec0  : Arm64.decode words0[0]  = some i0  := by decide
private theorem dec1  : Arm64.decode words0[1]  = some i1  := by decide
private theorem dec2  : Arm64.decode words0[2]  = some i2  := by decide
private theorem dec3  : Arm64.decode words0[3]  = some i3  := by decide
private theorem dec4  : Arm64.decode words0[4]  = some i4  := by decide
private theorem dec5  : Arm64.decode words0[5]  = some i5  := by decide
private theorem dec6  : Arm64.decode words0[6]  = some i6  := by decide
private theorem dec7  : Arm64.decode words0[7]  = some i7  := by decide
private theorem dec8  : Arm64.decode words0[8]  = some i8  := by decide
private theorem dec9  : Arm64.decode words0[9]  = some i9  := by decide
private theorem dec10 : Arm64.decode words0[10] = some i10 := by decide
private theorem dec11 : Arm64.decode words0[11] = some i11 := by decide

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

private theorem subs64_c_eq (x y : BitVec 64) :
    (AddWithCarry64 x (~~~y) true).2.c = decide (y.toNat ≤ x.toNat) := by
  dsimp only [AddWithCarry64, ↓reduceIte]
  simp only [BitVec.msb_eq_toNat, BitVec.toNat_add, BitVec.toNat_setWidth,
    BitVec.toNat_not, Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 65),
    Nat.mod_eq_of_lt (by omega : 2 ^ 64 - 1 - y.toNat < 2 ^ 65)]
  have hlt1 : 2 ^ 64 - 1 - y.toNat + x.toNat < 2 ^ 65 := by omega
  have hlt2 : 1 + (2 ^ 64 - 1 - y.toNat + x.toNat) < 2 ^ 65 := by omega
  simp only [Nat.mod_eq_of_lt hlt1]
  change decide ((1 + (2 ^ 64 - 1 - y.toNat + x.toNat)) % 2 ^ 65 ≥ 2 ^ 64) = _
  simp only [Nat.mod_eq_of_lt hlt2]
  by_cases hle : y.toNat ≤ x.toNat <;> simp [hle] <;> omega

private theorem subs64_z_eq (x y : BitVec 64) :
    ((AddWithCarry64 x (~~~y) true).1 == 0#64) = decide (x.toNat = y.toNat) := by
  dsimp only [AddWithCarry64, ↓reduceIte]
  have hval : (1#65 + ((~~~y).zeroExtend 65 + x.zeroExtend 65)).truncate 64 = x - y := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate, BitVec.toNat_add, BitVec.toNat_setWidth,
      BitVec.toNat_not, BitVec.toNat_sub,
      Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 65),
      Nat.mod_eq_of_lt (by omega : 2 ^ 64 - 1 - y.toNat < 2 ^ 65)]
    have h1 : (1#65 : BitVec 65).toNat = 1 := rfl
    rw [h1]
    omega
  change ((1#65 + ((~~~y).zeroExtend 65 + x.zeroExtend 65)).truncate 64 == 0#64) = _
  rw [hval]
  by_cases heq : x = y
  · subst heq; simp
  · have hne : x - y ≠ 0#64 := fun h => heq (by
      apply BitVec.eq_of_toNat_eq
      have ht := congrArg BitVec.toNat h
      simp [BitVec.toNat_sub] at ht
      omega)
    have hnat : x.toNat ≠ y.toNat := fun h => heq (BitVec.eq_of_toNat_eq h)
    simp [hne, hnat]

private theorem subs32_z_eq (x : BitVec 32) :
    ((AddWithCarry32 x (~~~0#32) true).1 == 0#32) = decide (x.toNat = 0) := by
  dsimp only [AddWithCarry32, ↓reduceIte]
  have hval : (1#33 + ((~~~0#32).zeroExtend 33 + x.zeroExtend 33)).truncate 32 = x := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate, BitVec.toNat_add, BitVec.toNat_setWidth]
    have h1 : (1#33 : BitVec 33).toNat = 1 := rfl
    have hnot : (~~~0#32 : BitVec 32).toNat = 2 ^ 32 - 1 := by decide
    rw [h1, hnot, Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 33),
      Nat.mod_eq_of_lt (by omega : 2 ^ 32 - 1 < 2 ^ 33)]
    omega
  change ((1#33 + ((~~~0#32).zeroExtend 33 + x.zeroExtend 33)).truncate 32 == 0#32) = _
  rw [hval]
  by_cases hz : x = 0#32
  · subst hz; simp
  · have hnat : x.toNat ≠ 0 := fun h => hz (BitVec.eq_of_toNat_eq h)
    simp [hz, hnat]

/-! ## Execution evaluation -/

private theorem step_i4 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i4 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) ∧
    ConditionHolds .LS s'.pstate =
      decide ((s.readReg64 (.gpr 5#5)).toNat ≤ (s.readReg64 (.gpr 3#5)).toNat) := by
  simp only [Arm64.Program.evalInst, i4, Arm64.execInstWithSvc,
    execAddSubShift, evalAddSub, shiftVal, shift64, Nat.zero_mod, BitVec.shiftLeft_zero,
    ↓reduceIte, Arm64.State.advancePC, Arm64.State.setPState, Arm64.State.writeReg,
    Arm64.State.writeReg64]
  refine ⟨trivial, trivial, trivial, trivial, fun _ => rfl, ?_⟩
  simp only [ConditionHolds, Arm64.State.readReg]
  have hc := subs64_c_eq (s.readReg64 (.gpr 5#5)) (s.readReg64 (.gpr 3#5))
  have hz := subs64_z_eq (s.readReg64 (.gpr 5#5)) (s.readReg64 (.gpr 3#5))
  have h1 : (AddWithCarry64 (s.readReg64 (.gpr 5#5)) (~~~(s.readReg64 (.gpr 3#5))) true).2.c =
      decide ((s.readReg64 (.gpr 3#5)).toNat ≤ (s.readReg64 (.gpr 5#5)).toNat) := hc
  have h2 : (AddWithCarry64 (s.readReg64 (.gpr 5#5)) (~~~(s.readReg64 (.gpr 3#5))) true).2.z =
      decide (s.readReg64 (.gpr 5#5) = s.readReg64 (.gpr 3#5)) := hz
  rw [h1, h2]
  by_cases hlt : (s.readReg64 (.gpr 5#5)).toNat < (s.readReg64 (.gpr 3#5)).toNat
  · have h1' : ¬((s.readReg64 (.gpr 3#5)).toNat ≤ (s.readReg64 (.gpr 5#5)).toNat) := by omega
    have h3' : (s.readReg64 (.gpr 5#5)).toNat ≤ (s.readReg64 (.gpr 3#5)).toNat := by omega
    simp [h1', h3']
  · by_cases heq : (s.readReg64 (.gpr 5#5)).toNat = (s.readReg64 (.gpr 3#5)).toNat
    · have hbv : s.readReg64 (.gpr 5#5) = s.readReg64 (.gpr 3#5) := BitVec.eq_of_toNat_eq heq
      simp [hbv]
    · have hgt : (s.readReg64 (.gpr 3#5)).toNat ≤ (s.readReg64 (.gpr 5#5)).toNat := by omega
      have hnot : ¬((s.readReg64 (.gpr 5#5)).toNat ≤ (s.readReg64 (.gpr 3#5)).toNat) := by omega
      have hne : s.readReg64 (.gpr 5#5) ≠ s.readReg64 (.gpr 3#5) :=
        fun h => heq (congrArg BitVec.toNat h)
      simp [hgt, hne, hnot]

private theorem step_i5 (prog : Arm64.Program) (s : Arm64.State)
    (hls : ConditionHolds .LS s.pstate =
      decide ((s.readReg64 (.gpr 5#5)).toNat ≤ (s.readReg64 (.gpr 3#5)).toNat)) :
    let s' := prog.evalInst i5 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) ∧
    ConditionHolds .CS s'.pstate =
      !(decide ((s.readReg64 (.gpr 5#5)).toNat ≤ (s.readReg64 (.gpr 3#5)).toNat) &&
        decide ((s.readReg64 (.gpr 3#5)).toNat < (s.readReg64 (.gpr 6#5)).toNat)) := by
  simp only [Arm64.Program.evalInst, i5, Arm64.execInstWithSvc, execCondCompare, hls]
  refine ⟨by split <;> rfl, by split <;> rfl, by split <;> rfl, by split <;> rfl,
    fun _ => by split <;> rfl, ?_⟩
  simp only [ConditionHolds]
  by_cases hact : (s.readReg64 (.gpr 5#5)).toNat ≤ (s.readReg64 (.gpr 3#5)).toNat
  · simp only [hact, decide_true, ↓reduceIte, Bool.true_and, Arm64.State.advancePC,
      Arm64.State.setPState, evalAddSub, Arm64.State.readReg]
    change (AddWithCarry64 (s.readReg64 (.gpr 3#5)) (~~~(s.readReg64 (.gpr 6#5))) true).2.c = _
    rw [subs64_c_eq]
    by_cases hwit : (s.readReg64 (.gpr 3#5)).toNat < (s.readReg64 (.gpr 6#5)).toNat
    · simp [hwit]
    · have hle : (s.readReg64 (.gpr 6#5)).toNat ≤ (s.readReg64 (.gpr 3#5)).toNat := by omega
      simp [hle, hwit]
  · simp only [hact, decide_false, Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.not_false,
      Arm64.State.advancePC, Arm64.State.setPState]
    decide

private theorem step_i6 (prog : Arm64.Program) (s : Arm64.State)
    (hcs : ConditionHolds .CS s.pstate = !b) :
    let s' := prog.evalInst i6 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr 7#5) = (if b then 1#64 else 0#64) ∧
    (∀ k : BitVec 5, k ≠ 7#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  simp only [Arm64.Program.evalInst, i6, Arm64.execInstWithSvc, execCondSelect,
    Arm64.State.writeReg, Arm64.State.advancePC]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  change (s.writeReg64 (.gpr 7#5) _).readReg64 (.gpr 7#5) = _
  rw [writeReg64_readReg64_same _ _ (by decide)]
  dsimp only [ConditionHolds] at hcs
  have hcc : (!s.pstate.c) = b := by simpa [ConditionHolds] using congrArg not hcs
  cases hb : b
  · have hcf : s.pstate.c = true := by revert hcc; cases s.pstate.c <;> simp [hb]
    simp [ConditionHolds, hcf, Arm64.State.readReg, Arm64.State.readReg64]
  · have hcf : s.pstate.c = false := by revert hcc; cases s.pstate.c <;> simp [hb]
    simp [ConditionHolds, hcf, Arm64.State.readReg, Arm64.State.readReg64]

private theorem step_i7 (prog : Arm64.Program) (s : Arm64.State) (v : BitVec 8)
    (hx4 : s.readReg64 (.gpr 4#5) = v.zeroExtend 64) :
    let s' := prog.evalInst i7 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) ∧
    ConditionHolds .EQ s'.pstate = decide (s.readReg64 (.gpr 4#5) = 0#64) := by
  simp only [Arm64.Program.evalInst, i7, Arm64.execInstWithSvc, execAddSubImm,
    evalAddSub, Bool.false_eq_true, ↓reduceIte, Arm64.State.advancePC, Arm64.State.setPState,
    Arm64.State.writeReg, Arm64.State.writeReg64]
  refine ⟨trivial, trivial, trivial, trivial, fun _ => rfl, ?_⟩
  simp only [ConditionHolds, Arm64.State.readReg, Arm64.State.readReg32, hx4]
  have h32 : ((v.zeroExtend 64).truncate 32 |>.zeroExtend 64).truncate 32 = v.zeroExtend 32 := by bv_omega
  have h0 : ((0#12 : BitVec 12).zeroExtend 64).truncate 32 = 0#32 := by decide
  rw [h32, h0]
  change ((AddWithCarry32 (v.zeroExtend 32) (~~~0#32) true).1 == 0#32) = _
  rw [subs32_z_eq]
  have hlt : v.toNat < 256 := v.isLt
  simp only [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : v.toNat < 2 ^ 32)]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  constructor
  · intro hv0; apply BitVec.eq_of_toNat_eq
    simpa [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : v.toNat < 2 ^ 64)] using hv0
  · intro hv0
    have := congrArg BitVec.toNat hv0
    simpa [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : v.toNat < 2 ^ 64)] using this

private theorem step_i8 (prog : Arm64.Program) (s : Arm64.State)
    (heq : ConditionHolds .EQ s.pstate = b1) :
    let s' := prog.evalInst i8 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr 7#5) = (if b1 then s.readReg64 (.gpr 7#5) else 0#64) ∧
    (∀ k : BitVec 5, k ≠ 7#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  simp only [Arm64.Program.evalInst, i8, Arm64.execInstWithSvc, execCondSelect,
    Arm64.State.writeReg, Arm64.State.advancePC, heq]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  change (s.writeReg64 (.gpr 7#5) _).readReg64 (.gpr 7#5) = _
  rw [writeReg64_readReg64_same _ _ (by decide)]
  cases b1 <;> simp [Arm64.State.readReg, Arm64.State.readReg64]

private theorem step_i9 (prog : Arm64.Program) (s : Arm64.State) (dst v : BitVec 64)
    (hx2 : s.readReg64 (.gpr 2#5) = dst) (hx7 : s.readReg64 (.gpr 7#5) = v)
    (hcan : s.mem.canWrite dst 8 = true) :
    let s' := prog.evalInst i9 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem.write64 dst v ∧
    s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  simp only [Arm64.Program.evalInst, i9, Arm64.execInstWithSvc, execStr, checkAddrSPAligned,
    checkRegSPAligned, evalAddrMode, AddrMode.baseReg, Arm64.MemWidth.bytes,
    Arm64.Memory.writeSized, hx2, BitVec.add_zero, hcan, hx7,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, Arm64.State.advancePC, Arm64.State.setMem]
  exact ⟨trivial, trivial, trivial, trivial, fun _ => rfl⟩

private theorem step_i10 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i10 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr 0#5) = 0#64 ∧
    (∀ k : BitVec 5, k ≠ 0#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  simp only [Arm64.Program.evalInst, i10, Arm64.execInstWithSvc, execMoveWide,
    Arm64.State.writeReg, Arm64.State.advancePC]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  change (s.writeReg64 (.gpr 0#5) 0#64).readReg64 (.gpr 0#5) = 0#64
  exact writeReg64_readReg64_same _ _ (by decide) _

private theorem step_i11 (prog : Arm64.Program) (s : Arm64.State) (target : BitVec 64)
    (hx30 : s.readReg64 (.gpr 30#5) = target) :
    let s' := prog.evalInst i11 s
    s'.pc = target ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  simp only [Arm64.Program.evalInst, i11, Arm64.execInstWithSvc, hx30, Arm64.State.setPC]
  exact ⟨trivial, trivial, trivial, trivial, fun _ => rfl⟩

set_option maxHeartbeats 800000 in
private theorem eval_fn (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hentry : spec.entry m a)
    (hfix : fixEnv e) (hadm : Contract.Admissible (argsList a) (spec.stackBound .arm64 m a)
      (spec.readable m a) (spec.writable m a) e m) :
    ∃ f evs,
      DWalk e.prog e.mkEvent 0 e.state f evs ∧
      evs.flatMap Event.accesses =
        [⟨false, addr a.epoch, 8⟩,
         ⟨false, addr a.validator + 0x58#64, 1⟩,
         ⟨false, addr a.validator + 0x68#64, 8⟩,
         ⟨false, addr a.validator + 0x78#64, 8⟩,
         ⟨true, addr a.out, 8⟩] ∧
      Contract.project e f evs =
        { status := 0
          after := fun p => f.mem.read8 p
          reads := Contract.dataBytes e false evs
          writes := Contract.dataBytes e true evs
          calls := []
          effects := []
          stack := 0
          steps := 12 } ∧
      evs.length = 12 ∧
      (∀ p, f.mem.read8 p =
        (e.state.mem.write64 (addr a.out) (if ref m a then 1#64 else 0#64)).read8 p) ∧
      (∀ p, ¬spec.writable m a p → f.mem.read8 p = m p) ∧
      (∀ p ∈ Contract.dataBytes e false evs, spec.readable m a p) ∧
      (∀ p ∈ Contract.dataBytes e true evs, spec.writable m a p) ∧
      Contract.Returned e f := by
  obtain ⟨hprog, hbytes, hoff0, hmkEv⟩ := hfix
  obtain ⟨_, _, _, hfit_v, hfit_e, hfit_o, _, _⟩ := hentry
  unfold Fits at hfit_v hfit_e hfit_o
  have hload := hadm.loaded
  have hrun0 := hadm.running
  have hpc0 : e.state.pc = e.base := by
    rw [hadm.pc, hoff0]; simp
  let s0 := e.state
  have hx0 : s0.readReg64 (.gpr 0#5) = addr a.validator := by
    have h := hadm.argRegs 0 (by simp [argsList])
    simpa [argReg, argsList, addr] using h
  have hx1 : s0.readReg64 (.gpr 1#5) = addr a.epoch := by
    have h := hadm.argRegs 1 (by simp [argsList])
    simpa [argReg, argsList, addr] using h
  have hx2 : s0.readReg64 (.gpr 2#5) = addr a.out := by
    have h := hadm.argRegs 2 (by simp [argsList])
    simpa [argReg, argsList, addr] using h
  have hcanR_ep : s0.mem.canRead (addr a.epoch) 8 = true := by
    apply canRead_of_pointwise
    intro j hj
    apply hadm.readPerm
    right
    unfold Within
    rw [addr_add_nat a.epoch j (by omega)]
    simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.epoch + j < 2 ^ 64)]
    omega
  have hcanR_sl : s0.mem.canRead (addr a.validator + 0x58#64) 1 = true := by
    apply canRead_of_pointwise
    intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    rw [BitVec.add_zero]
    apply hadm.readPerm
    left
    unfold Within
    rw [addr_add_nat a.validator 0x58 (by omega)]
    simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.validator + 0x58 < 2 ^ 64)]
    omega
  have hcanR_act : s0.mem.canRead (addr a.validator + 0x68#64) 8 = true := by
    apply canRead_of_pointwise
    intro j hj
    apply hadm.readPerm
    left
    unfold Within
    have hadd : addr a.validator + 0x68#64 + BitVec.ofNat 64 j = addr (a.validator + (0x68 + j)) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact addr_add_nat a.validator (0x68 + j) (by omega)
    rw [hadd]
    simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.validator + (0x68 + j) < 2 ^ 64)]
    omega
  have hcanR_wit : s0.mem.canRead (addr a.validator + 0x78#64) 8 = true := by
    apply canRead_of_pointwise
    intro j hj
    apply hadm.readPerm
    left
    unfold Within
    have hadd : addr a.validator + 0x78#64 + BitVec.ofNat 64 j = addr (a.validator + (0x78 + j)) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact addr_add_nat a.validator (0x78 + j) (by omega)
    rw [hadd]
    simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.validator + (0x78 + j) < 2 ^ 64)]
    omega
  have hcanW_out : s0.mem.canWrite (addr a.out) 8 = true := by
    apply canWrite_of_pointwise
    intro j hj
    refine (hadm.writePerm _ ?_).2
    show Within a.out 8 (addr a.out + BitVec.ofNat 64 j)
    unfold Within
    rw [addr_add_nat a.out j (by omega)]
    simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.out + j < 2 ^ 64)]
    omega
  -- Step 0: ldr x3, [x1]
  have hfetch0 : e.prog.fetchMem s0.mem s0.pc = some i0 := by
    rw [← dec0, hpc0, hprog]
    simpa [BitVec.mul_zero, BitVec.add_zero] using
      fetch_word_at e.base words0 s0.mem (by rw [← hprog]; exact hload) ⟨0, by decide⟩
  let s1 := e.prog.evalInst i0 s0
  have hs1 : s1 = (s0.writeReg64 (.gpr 3#5) (s0.mem.read64 (addr a.epoch))).advancePC := by
    change Arm64.execInstWithSvc (Arm64.evalSvc e.prog.svc) i0 s0 = _
    simp only [i0, Arm64.execInstWithSvc, execLdr, checkAddrSPAligned,
      checkRegSPAligned, evalAddrMode, AddrMode.baseReg, Arm64.State.writeReg,
      Arm64.MemWidth.bytes, Arm64.Memory.readSized, hx1, BitVec.add_zero, hcanR_ep,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  -- Step 1: ldrb w4, [x0, #0x58]
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * 1) := by
    rw [hs1]; change s0.pc + 4#64 = _; rw [hpc0]
  have hs1_mem : s1.mem = s0.mem := by rw [hs1]; rfl
  have hs1_run : s1.status = .Running := by rw [hs1]; exact hrun0
  have hs1_sp : s1.sp = s0.sp := by rw [hs1]; rfl
  have hs1_x0 : s1.readReg64 (.gpr 0#5) = addr a.validator := by
    rw [hs1]; change (s0.writeReg64 (.gpr 3#5) _).readReg64 (.gpr 0#5) = _
    rw [writeReg64_readReg64_diff _ _ _ _ (by decide), hx0]
  have hfetch1 : e.prog.fetchMem s1.mem s1.pc = some i1 := by
    rw [← dec1, hs1_pc, hs1_mem, hprog]
    exact fetch_word_at e.base words0 s0.mem (by rw [← hprog]; exact hload) ⟨1, by decide⟩
  let s2 := e.prog.evalInst i1 s1
  have hs2 : s2 = (s1.writeReg64 (.gpr 4#5)
      ((s0.mem.read8 (addr a.validator + 0x58#64)).zeroExtend 64)).advancePC := by
    change Arm64.execInstWithSvc (Arm64.evalSvc e.prog.svc) i1 s1 = _
    simp only [i1, Arm64.execInstWithSvc, execLdr, checkAddrSPAligned,
      checkRegSPAligned, evalAddrMode, AddrMode.baseReg, Arm64.State.writeReg,
      Arm64.MemWidth.bytes, Arm64.Memory.readSized, hs1_x0, hs1_mem, hcanR_sl,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have htr : (((s0.mem.read8 (addr a.validator + 0x58#64)).zeroExtend 64).truncate 32).zeroExtend 64 =
        (s0.mem.read8 (addr a.validator + 0x58#64)).zeroExtend 64 := by
      apply BitVec.eq_of_toNat_eq
      have hlt : (s0.mem.read8 (addr a.validator + 0x58#64)).toNat < 256 := (s0.mem.read8 _).isLt
      simp [BitVec.truncate, BitVec.toNat_setWidth]
    rw [htr]
  -- Step 2: ldr x5, [x0, #0x68]
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * 2) := by
    rw [hs2]; change (s1.writeReg64 (.gpr 4#5) _).pc + 4#64 = _; change s1.pc + 4#64 = _
    rw [hs1_pc]; bv_omega
  have hs2_mem : s2.mem = s0.mem := by rw [hs2]; exact hs1_mem
  have hs2_run : s2.status = .Running := by rw [hs2]; exact hs1_run
  have hs2_sp : s2.sp = s0.sp := by rw [hs2]; exact hs1_sp
  have hs2_x0 : s2.readReg64 (.gpr 0#5) = addr a.validator := by
    rw [hs2]; change (s1.writeReg64 (.gpr 4#5) _).readReg64 (.gpr 0#5) = _
    rw [writeReg64_readReg64_diff _ _ _ _ (by decide), hs1_x0]
  have hfetch2 : e.prog.fetchMem s2.mem s2.pc = some i2 := by
    rw [← dec2, hs2_pc, hs2_mem, hprog]
    exact fetch_word_at e.base words0 s0.mem (by rw [← hprog]; exact hload) ⟨2, by decide⟩
  let s3 := e.prog.evalInst i2 s2
  have hs3 : s3 = (s2.writeReg64 (.gpr 5#5) (s0.mem.read64 (addr a.validator + 0x68#64))).advancePC := by
    change Arm64.execInstWithSvc (Arm64.evalSvc e.prog.svc) i2 s2 = _
    simp only [i2, Arm64.execInstWithSvc, execLdr, checkAddrSPAligned,
      checkRegSPAligned, evalAddrMode, AddrMode.baseReg, Arm64.State.writeReg,
      Arm64.MemWidth.bytes, Arm64.Memory.readSized, hs2_x0, hs2_mem, hcanR_act,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  -- Step 3: ldr x6, [x0, #0x78]
  have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (4 * 3) := by
    rw [hs3]; change (s2.writeReg64 (.gpr 5#5) _).pc + 4#64 = _; change s2.pc + 4#64 = _
    rw [hs2_pc]; bv_omega
  have hs3_mem : s3.mem = s0.mem := by rw [hs3]; exact hs2_mem
  have hs3_run : s3.status = .Running := by rw [hs3]; exact hs2_run
  have hs3_sp : s3.sp = s0.sp := by rw [hs3]; exact hs2_sp
  have hs3_x0 : s3.readReg64 (.gpr 0#5) = addr a.validator := by
    rw [hs3]; change (s2.writeReg64 (.gpr 5#5) _).readReg64 (.gpr 0#5) = _
    rw [writeReg64_readReg64_diff _ _ _ _ (by decide), hs2_x0]
  have hfetch3 : e.prog.fetchMem s3.mem s3.pc = some i3 := by
    rw [← dec3, hs3_pc, hs3_mem, hprog]
    exact fetch_word_at e.base words0 s0.mem (by rw [← hprog]; exact hload) ⟨3, by decide⟩
  let s4 := e.prog.evalInst i3 s3
  have hs4 : s4 = (s3.writeReg64 (.gpr 6#5) (s0.mem.read64 (addr a.validator + 0x78#64))).advancePC := by
    change Arm64.execInstWithSvc (Arm64.evalSvc e.prog.svc) i3 s3 = _
    simp only [i3, Arm64.execInstWithSvc, execLdr, checkAddrSPAligned,
      checkRegSPAligned, evalAddrMode, AddrMode.baseReg, Arm64.State.writeReg,
      Arm64.MemWidth.bytes, Arm64.Memory.readSized, hs3_x0, hs3_mem, hcanR_wit,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  -- Key register values in s4
  have hs4_x3 : s4.readReg64 (.gpr 3#5) = s0.mem.read64 (addr a.epoch) := by
    rw [hs4]; change (s3.writeReg64 (.gpr 6#5) _).readReg64 (.gpr 3#5) = _
    rw [writeReg64_readReg64_diff _ _ _ _ (by decide)]
    rw [hs3]; change (s2.writeReg64 (.gpr 5#5) _).readReg64 (.gpr 3#5) = _
    rw [writeReg64_readReg64_diff _ _ _ _ (by decide)]
    rw [hs2]; change (s1.writeReg64 (.gpr 4#5) _).readReg64 (.gpr 3#5) = _
    rw [writeReg64_readReg64_diff _ _ _ _ (by decide)]
    rw [hs1]; change (s0.writeReg64 (.gpr 3#5) _).readReg64 (.gpr 3#5) = _
    exact writeReg64_readReg64_same _ _ (by decide) _
  have hs4_x4 : s4.readReg64 (.gpr 4#5) = (s0.mem.read8 (addr a.validator + 0x58#64)).zeroExtend 64 := by
    rw [hs4]; change (s3.writeReg64 (.gpr 6#5) _).readReg64 (.gpr 4#5) = _
    rw [writeReg64_readReg64_diff _ _ _ _ (by decide)]
    rw [hs3]; change (s2.writeReg64 (.gpr 5#5) _).readReg64 (.gpr 4#5) = _
    rw [writeReg64_readReg64_diff _ _ _ _ (by decide)]
    rw [hs2]; change (s1.writeReg64 (.gpr 4#5) _).readReg64 (.gpr 4#5) = _
    exact writeReg64_readReg64_same _ _ (by decide) _
  have hs4_x5 : s4.readReg64 (.gpr 5#5) = s0.mem.read64 (addr a.validator + 0x68#64) := by
    rw [hs4]; change (s3.writeReg64 (.gpr 6#5) _).readReg64 (.gpr 5#5) = _
    rw [writeReg64_readReg64_diff _ _ _ _ (by decide)]
    rw [hs3]; change (s2.writeReg64 (.gpr 5#5) _).readReg64 (.gpr 5#5) = _
    exact writeReg64_readReg64_same _ _ (by decide) _
  have hs4_x6 : s4.readReg64 (.gpr 6#5) = s0.mem.read64 (addr a.validator + 0x78#64) := by
    rw [hs4]; change (s3.writeReg64 (.gpr 6#5) _).readReg64 (.gpr 6#5) = _
    exact writeReg64_readReg64_same _ _ (by decide) _
  have hs4_regs_keep : ∀ k : BitVec 5, k ≠ 3#5 → k ≠ 4#5 → k ≠ 5#5 → k ≠ 6#5 →
      s4.readReg64 (.gpr k) = s0.readReg64 (.gpr k) := by
    intro k hk3 hk4 hk5 hk6
    rw [hs4]; change (s3.writeReg64 (.gpr 6#5) _).readReg64 (.gpr k) = _
    rw [writeReg64_readReg64_diff _ _ _ _ hk6]
    rw [hs3]; change (s2.writeReg64 (.gpr 5#5) _).readReg64 (.gpr k) = _
    rw [writeReg64_readReg64_diff _ _ _ _ hk5]
    rw [hs2]; change (s1.writeReg64 (.gpr 4#5) _).readReg64 (.gpr k) = _
    rw [writeReg64_readReg64_diff _ _ _ _ hk4]
    rw [hs1]; change (s0.writeReg64 (.gpr 3#5) _).readReg64 (.gpr k) = _
    rw [writeReg64_readReg64_diff _ _ _ _ hk3]
  have hs4_x2 : s4.readReg64 (.gpr 2#5) = addr a.out := by
    rw [hs4_regs_keep 2#5 (by decide) (by decide) (by decide) (by decide), hx2]
  have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (4 * 4) := by
    rw [hs4]; change (s3.writeReg64 (.gpr 6#5) _).pc + 4#64 = _; change s3.pc + 4#64 = _
    rw [hs3_pc]; bv_omega
  have hs4_mem : s4.mem = s0.mem := by rw [hs4]; exact hs3_mem
  have hs4_run : s4.status = .Running := by rw [hs4]; exact hs3_run
  have hs4_sp : s4.sp = s0.sp := by rw [hs4]; exact hs3_sp
  -- Step 4: cmp x5, x3
  have hfetch4 : e.prog.fetchMem s4.mem s4.pc = some i4 := by
    rw [← dec4, hs4_pc, hs4_mem, hprog]
    exact fetch_word_at e.base words0 s0.mem (by rw [← hprog]; exact hload) ⟨4, by decide⟩
  let s5 := e.prog.evalInst i4 s4
  obtain ⟨hs5_pc0, hs5_mem0, hs5_run0, hs5_sp0, hs5_regs, hs5_ls⟩ := step_i4 e.prog s4
  have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (4 * 5) := by
    dsimp only [s5]; rw [hs5_pc0, hs4_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs5_mem : s5.mem = s0.mem := by dsimp only [s5]; rw [hs5_mem0, hs4_mem]
  have hs5_run : s5.status = .Running := by dsimp only [s5]; rw [hs5_run0, hs4_run]
  have hs5_sp : s5.sp = s0.sp := by dsimp only [s5]; rw [hs5_sp0, hs4_sp]
  -- Step 5: ccmp x3, x6, #0x2, ls
  have hfetch5 : e.prog.fetchMem s5.mem s5.pc = some i5 := by
    rw [← dec5, hs5_pc, hs5_mem, hprog]
    exact fetch_word_at e.base words0 s0.mem (by rw [← hprog]; exact hload) ⟨5, by decide⟩
  let s6 := e.prog.evalInst i5 s5
  obtain ⟨hs6_pc0, hs6_mem0, hs6_run0, hs6_sp0, hs6_regs0, hs6_cs0⟩ := step_i5 e.prog s5 hs5_ls
  have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (4 * 6) := by
    dsimp only [s6]; rw [hs6_pc0, hs5_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs6_mem : s6.mem = s0.mem := by dsimp only [s6]; rw [hs6_mem0, hs5_mem]
  have hs6_run : s6.status = .Running := by dsimp only [s6]; rw [hs6_run0, hs5_run]
  have hs6_sp : s6.sp = s0.sp := by dsimp only [s6]; rw [hs6_sp0, hs5_sp]
  have hs6_regs : ∀ k : BitVec 5, s6.readReg64 (.gpr k) = s4.readReg64 (.gpr k) := fun k => by
    dsimp only [s6]; rw [hs6_regs0 k, hs5_regs k]
  have hs6_cs : ConditionHolds .CS s6.pstate =
      !(decide ((s4.readReg64 (.gpr 5#5)).toNat ≤ (s4.readReg64 (.gpr 3#5)).toNat) &&
        decide ((s4.readReg64 (.gpr 3#5)).toNat < (s4.readReg64 (.gpr 6#5)).toNat)) := by
    dsimp only [s6]; rw [hs6_cs0, hs5_regs 5#5, hs5_regs 3#5, hs5_regs 6#5]
  -- Step 6: cset x7, lo
  have hfetch6 : e.prog.fetchMem s6.mem s6.pc = some i6 := by
    rw [← dec6, hs6_pc, hs6_mem, hprog]
    exact fetch_word_at e.base words0 s0.mem (by rw [← hprog]; exact hload) ⟨6, by decide⟩
  let s7 := e.prog.evalInst i6 s6
  obtain ⟨hs7_pc0, hs7_mem0, hs7_run0, hs7_sp0, hs7_x7, hs7_regs_ne⟩ := step_i6 e.prog s6 hs6_cs
  have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 (4 * 7) := by
    dsimp only [s7]; rw [hs7_pc0, hs6_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs7_mem : s7.mem = s0.mem := by dsimp only [s7]; rw [hs7_mem0, hs6_mem]
  have hs7_run : s7.status = .Running := by dsimp only [s7]; rw [hs7_run0, hs6_run]
  have hs7_sp : s7.sp = s0.sp := by dsimp only [s7]; rw [hs7_sp0, hs6_sp]
  have hs7_x4 : s7.readReg64 (.gpr 4#5) = (s0.mem.read8 (addr a.validator + 0x58#64)).zeroExtend 64 := by
    dsimp only [s7]; rw [hs7_regs_ne 4#5 (by decide), hs6_regs 4#5, hs4_x4]
  -- Step 7: cmp w4, #0
  have hfetch7 : e.prog.fetchMem s7.mem s7.pc = some i7 := by
    rw [← dec7, hs7_pc, hs7_mem, hprog]
    exact fetch_word_at e.base words0 s0.mem (by rw [← hprog]; exact hload) ⟨7, by decide⟩
  let s8 := e.prog.evalInst i7 s7
  obtain ⟨hs8_pc0, hs8_mem0, hs8_run0, hs8_sp0, hs8_regs, hs8_eq0⟩ :=
    step_i7 e.prog s7 (s0.mem.read8 (addr a.validator + 0x58#64)) hs7_x4
  have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 (4 * 8) := by
    dsimp only [s8]; rw [hs8_pc0, hs7_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs8_mem : s8.mem = s0.mem := by dsimp only [s8]; rw [hs8_mem0, hs7_mem]
  have hs8_run : s8.status = .Running := by dsimp only [s8]; rw [hs8_run0, hs7_run]
  have hs8_sp : s8.sp = s0.sp := by dsimp only [s8]; rw [hs8_sp0, hs7_sp]
  have hs8_eq : ConditionHolds .EQ s8.pstate = decide (s4.readReg64 (.gpr 4#5) = 0#64) := by
    dsimp only [s8]; rw [hs8_eq0, hs7_x4, hs4_x4]
  -- Step 8: csel x7, x7, xzr, eq
  have hfetch8 : e.prog.fetchMem s8.mem s8.pc = some i8 := by
    rw [← dec8, hs8_pc, hs8_mem, hprog]
    exact fetch_word_at e.base words0 s0.mem (by rw [← hprog]; exact hload) ⟨8, by decide⟩
  let s9 := e.prog.evalInst i8 s8
  obtain ⟨hs9_pc0, hs9_mem0, hs9_run0, hs9_sp0, hs9_x70, hs9_regs_ne0⟩ := step_i8 e.prog s8 hs8_eq
  have hs9_pc : s9.pc = e.base + BitVec.ofNat 64 (4 * 9) := by
    dsimp only [s9]; rw [hs9_pc0, hs8_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs9_mem : s9.mem = s0.mem := by dsimp only [s9]; rw [hs9_mem0, hs8_mem]
  have hs9_run : s9.status = .Running := by dsimp only [s9]; rw [hs9_run0, hs8_run]
  have hs9_sp : s9.sp = s0.sp := by dsimp only [s9]; rw [hs9_sp0, hs8_sp]
  have hs9_x7 : s9.readReg64 (.gpr 7#5) = (if ref m a then 1#64 else 0#64) := by
    have hs4_ep_val : u64At m a.epoch = (s4.readReg64 (.gpr 3#5)).toNat := by
      rw [hs4_x3, read64_eq_u64At s0.mem a.epoch (by unfold Fits; exact hfit_e)]
      congr 1; funext p; exact (hadm.memory p).symm
    have hs4_act_val : u64At m (a.validator + 104) = (s4.readReg64 (.gpr 5#5)).toNat := by
      rw [hs4_x5, show (0x68#64 : BitVec 64) = BitVec.ofNat 64 104 from rfl,
        addr_add_nat a.validator 104 (by omega),
        read64_eq_u64At s0.mem (a.validator + 104) (by unfold Fits; omega)]
      congr 1; funext p; exact (hadm.memory p).symm
    have hs4_wit_val : u64At m (a.validator + 120) = (s4.readReg64 (.gpr 6#5)).toNat := by
      rw [hs4_x6, show (0x78#64 : BitVec 64) = BitVec.ofNat 64 120 from rfl,
        addr_add_nat a.validator 120 (by omega),
        read64_eq_u64At s0.mem (a.validator + 120) (by unfold Fits; omega)]
      congr 1; funext p; exact (hadm.memory p).symm
    have hs4_sl_val : decide (u8At m (a.validator + 88) = 0) =
        decide (s4.readReg64 (.gpr 4#5) = 0#64) := by
      rw [hs4_x4, show (0x58#64 : BitVec 64) = BitVec.ofNat 64 88 from rfl,
        addr_add_nat a.validator 88 (by omega)]
      apply Bool.eq_iff_iff.mpr
      simp only [u8At, byteAt, addr, Lantern.Reference.addr, UInt8.toNat, decide_eq_true_eq,
        ← hadm.memory (BitVec.ofNat 64 (a.validator + 88))]
      have hlt : (s0.mem.read8 (BitVec.ofNat 64 (a.validator + 88))).toNat < 256 := (s0.mem.read8 _).isLt
      have hlt64 : (s0.mem.read8 (BitVec.ofNat 64 (a.validator + 88))).toNat < 2 ^ 64 := by omega
      constructor
      · intro h
        have h' : (s0.mem.read8 (BitVec.ofNat 64 (a.validator + 88))).toNat = 0 := h
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlt64, h']; rfl
      · intro h
        have h' := congrArg BitVec.toNat h
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlt64] at h'
        exact h'
    have href : ref m a = (decide (s4.readReg64 (.gpr 4#5) = 0#64) &&
        (decide ((s4.readReg64 (.gpr 5#5)).toNat ≤ (s4.readReg64 (.gpr 3#5)).toNat) &&
         decide ((s4.readReg64 (.gpr 3#5)).toNat < (s4.readReg64 (.gpr 6#5)).toNat))) := by
      rw [ref_eq, Bool.and_assoc, hs4_sl_val, hs4_act_val, hs4_ep_val, hs4_wit_val]
    rw [href]
    dsimp only [s9, s8, s7]
    rw [hs9_x70, hs8_regs 7#5, hs7_x7]
    cases decide (s4.readReg64 (.gpr 4#5) = 0#64) <;>
      cases (decide ((s4.readReg64 (.gpr 5#5)).toNat ≤ (s4.readReg64 (.gpr 3#5)).toNat) &&
             decide ((s4.readReg64 (.gpr 3#5)).toNat < (s4.readReg64 (.gpr 6#5)).toNat)) <;> rfl
  have hs9_regs_ne : ∀ k : BitVec 5, k ≠ 7#5 → s9.readReg64 (.gpr k) = s4.readReg64 (.gpr k) := by
    intro k hk
    dsimp only [s9, s8, s7]
    rw [hs9_regs_ne0 k hk, hs8_regs k, hs7_regs_ne k hk, hs6_regs k]
  -- Step 9: str x7, [x2]
  have hfetch9 : e.prog.fetchMem s9.mem s9.pc = some i9 := by
    rw [← dec9, hs9_pc, hs9_mem, hprog]
    exact fetch_word_at e.base words0 s0.mem (by rw [← hprog]; exact hload) ⟨9, by decide⟩
  let s10 := e.prog.evalInst i9 s9
  have hs9_x2 : s9.readReg64 (.gpr 2#5) = addr a.out := by
    rw [hs9_regs_ne 2#5 (by decide), hs4_x2]
  have hcanW_out9 : s9.mem.canWrite (addr a.out) 8 = true := by rw [hs9_mem]; exact hcanW_out
  obtain ⟨hs10_pc0, hs10_mem0, hs10_run0, hs10_sp0, hs10_regs0⟩ :=
    step_i9 e.prog s9 (addr a.out) (if ref m a then 1#64 else 0#64) hs9_x2 hs9_x7 hcanW_out9
  have hs10_pc : s10.pc = e.base + BitVec.ofNat 64 (4 * 10) := by
    dsimp only [s10]; rw [hs10_pc0, hs9_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs10_mem : s10.mem = s0.mem.write64 (addr a.out) (if ref m a then 1#64 else 0#64) := by
    dsimp only [s10]; rw [hs10_mem0, hs9_mem]
  have hs10_run : s10.status = .Running := by dsimp only [s10]; rw [hs10_run0, hs9_run]
  have hs10_sp : s10.sp = s0.sp := by dsimp only [s10]; rw [hs10_sp0, hs9_sp]
  have hs10_regs : ∀ k : BitVec 5, s10.readReg64 (.gpr k) = s9.readReg64 (.gpr k) := fun k => by
    dsimp only [s10]; exact hs10_regs0 k
  have hs10_loaded : e.prog.CodeLoaded s10.mem := by
    have hload' := hload
    unfold Arm64.Program.CodeLoaded at hload'
    rw [hs10_mem]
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
  -- Step 10: mov x0, #0
  have hfetch10 : e.prog.fetchMem s10.mem s10.pc = some i10 := by
    rw [← dec10, hs10_pc, hprog]
    exact fetch_word_at e.base words0 s10.mem (by rw [← hprog]; exact hs10_loaded) ⟨10, by decide⟩
  let s11 := e.prog.evalInst i10 s10
  obtain ⟨hs11_pc0, hs11_mem0, hs11_run0, hs11_sp0, hs11_x00, hs11_regs_ne0⟩ := step_i10 e.prog s10
  have hs11_pc : s11.pc = e.base + BitVec.ofNat 64 (4 * 11) := by
    dsimp only [s11]; rw [hs11_pc0, hs10_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs11_mem : s11.mem = s10.mem := by dsimp only [s11]; exact hs11_mem0
  have hs11_run : s11.status = .Running := by dsimp only [s11]; rw [hs11_run0, hs10_run]
  have hs11_sp : s11.sp = s0.sp := by dsimp only [s11]; rw [hs11_sp0, hs10_sp]
  have hs11_x0 : s11.readReg64 (.gpr 0#5) = 0#64 := by dsimp only [s11]; exact hs11_x00
  have hs11_regs_ne : ∀ k : BitVec 5, k ≠ 0#5 → s11.readReg64 (.gpr k) = s10.readReg64 (.gpr k) :=
    fun k hk => by dsimp only [s11]; exact hs11_regs_ne0 k hk
  -- Step 11: ret
  have hfetch11 : e.prog.fetchMem s11.mem s11.pc = some i11 := by
    rw [← dec11, hs11_pc, hs11_mem, hprog]
    exact fetch_word_at e.base words0 s10.mem (by rw [← hprog]; exact hs10_loaded) ⟨11, by decide⟩
  let s12 := e.prog.evalInst i11 s11
  have hs11_x30 : s11.readReg64 (.gpr 30#5) = ret e := by
    rw [hs11_regs_ne 30#5 (by decide), hs10_regs, hs9_regs_ne 30#5 (by decide),
      hs4_regs_keep 30#5 (by decide) (by decide) (by decide) (by decide)]
    rfl
  obtain ⟨hs12_pc, hs12_mem0, hs12_run0, hs12_sp0, hs12_regs0⟩ := step_i11 e.prog s11 (ret e) hs11_x30
  have hs12_mem : s12.mem = s11.mem := by dsimp only [s12]; exact hs12_mem0
  have hs12_run : s12.status = .Running := by dsimp only [s12]; rw [hs12_run0, hs11_run]
  have hs12_sp : s12.sp = s0.sp := by dsimp only [s12]; rw [hs12_sp0, hs11_sp]
  have hs12_regs : ∀ k : BitVec 5, s12.readReg64 (.gpr k) = s11.readReg64 (.gpr k) := fun k => by
    dsimp only [s12]; exact hs12_regs0 k
  -- Assemble DWalk
  let evs : List Event :=
    [mkEv i0 s0, mkEv i1 s1, mkEv i2 s2, mkEv i3 s3, mkEv i4 s4, mkEv i5 s5,
     mkEv i6 s6, mkEv i7 s7, mkEv i8 s8, mkEv i9 s9, mkEv i10 s10, mkEv i11 s11]
  have hwalk : DWalk e.prog e.mkEvent 0 e.state s12 evs := by
    rw [hmkEv]
    refine dwalk_flat_step hrun0 hfetch0 rfl rfl ?_
    refine dwalk_flat_step hs1_run hfetch1 rfl rfl ?_
    refine dwalk_flat_step hs2_run hfetch2 rfl rfl ?_
    refine dwalk_flat_step hs3_run hfetch3 rfl rfl ?_
    refine dwalk_flat_step hs4_run hfetch4 rfl rfl ?_
    refine dwalk_flat_step hs5_run hfetch5 rfl rfl ?_
    refine dwalk_flat_step hs6_run hfetch6 rfl rfl ?_
    refine dwalk_flat_step hs7_run hfetch7 rfl rfl ?_
    refine dwalk_flat_step hs8_run hfetch8 rfl rfl ?_
    refine dwalk_flat_step hs9_run hfetch9 rfl rfl ?_
    refine dwalk_flat_step hs10_run hfetch10 rfl rfl ?_
    exact DWalk.last hs11_run hfetch11 rfl hs12_run
  have hevs_acc : evs.flatMap Event.accesses =
      [⟨false, addr a.epoch, 8⟩,
       ⟨false, addr a.validator + 0x58#64, 1⟩,
       ⟨false, addr a.validator + 0x68#64, 8⟩,
       ⟨false, addr a.validator + 0x78#64, 8⟩,
       ⟨true, addr a.out, 8⟩] := by
    simp only [evs, mkEv, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      dataAccesses, i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11,
      evalAddrMode, Arm64.MemWidth.bytes, s0, hx1, hs1_x0, hs2_x0, hs3_x0, hs9_x2,
      BitVec.add_zero, List.cons_append, List.nil_append]
  have hreads : ∀ p ∈ Contract.dataBytes e false evs, spec.readable m a p := by
    intro p hp
    unfold Contract.dataBytes at hp
    rw [hevs_acc] at hp
    simp only [List.mem_filter, List.mem_flatMap] at hp
    rcases hp with ⟨⟨d, hd, haddr⟩, _⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with ⟨rfl | rfl | rfl | rfl | rfl, hwr⟩
    · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at haddr
      rcases haddr with ⟨j, hj, rfl⟩
      right; unfold Within
      rw [addr_add_nat a.epoch j (by omega)]
      simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.epoch + j < 2 ^ 64)]
      omega
    · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at haddr
      rcases haddr with ⟨j, hj, rfl⟩
      have hj0 : j = 0 := by omega
      subst hj0; rw [BitVec.add_zero]
      left; unfold Within
      rw [addr_add_nat a.validator 0x58 (by omega)]
      simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.validator + 0x58 < 2 ^ 64)]
      omega
    · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at haddr
      rcases haddr with ⟨j, hj, rfl⟩
      left; unfold Within
      have hadd : addr a.validator + 0x68#64 + BitVec.ofNat 64 j = addr (a.validator + (0x68 + j)) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact addr_add_nat a.validator (0x68 + j) (by omega)
      rw [hadd]
      simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.validator + (0x68 + j) < 2 ^ 64)]
      omega
    · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at haddr
      rcases haddr with ⟨j, hj, rfl⟩
      left; unfold Within
      have hadd : addr a.validator + 0x78#64 + BitVec.ofNat 64 j = addr (a.validator + (0x78 + j)) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact addr_add_nat a.validator (0x78 + j) (by omega)
      rw [hadd]
      simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.validator + (0x78 + j) < 2 ^ 64)]
      omega
    · simp at hwr
  have hwrites : ∀ p ∈ Contract.dataBytes e true evs, spec.writable m a p := by
    intro p hp
    unfold Contract.dataBytes at hp
    rw [hevs_acc] at hp
    simp only [List.mem_filter, List.mem_flatMap] at hp
    rcases hp with ⟨⟨d, hd, haddr⟩, _⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with ⟨rfl | rfl | rfl | rfl | rfl, hwr⟩
    · simp at hwr
    · simp at hwr
    · simp at hwr
    · simp at hwr
    · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at haddr
      rcases haddr with ⟨j, hj, rfl⟩
      show Within a.out 8 (addr a.out + BitVec.ofNat 64 j)
      unfold Within
      rw [addr_add_nat a.out j (by omega)]
      simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.out + j < 2 ^ 64)]
      omega
  have hcalls : Contract.calls e evs = [] := by
    apply calls_eq_nil_of_all
    intro ev hev
    simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have hstk : Contract.stackUse e evs = 0 := by
    apply stackUse_eq_zero_of_sp
    intro ev hev
    simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    · exact hs1_sp
    · exact hs2_sp
    · exact hs3_sp
    · exact hs4_sp
    · exact hs5_sp
    · exact hs6_sp
    · exact hs7_sp
    · exact hs8_sp
    · exact hs9_sp
    · exact hs10_sp
    · exact hs11_sp
  have hstatus : (s12.readReg64 (argReg 0)).toNat = 0 := by
    change (s12.readReg64 (.gpr 0#5)).toNat = 0
    dsimp only [s12]; rw [hs12_regs 0#5]
    rw [hs11_x0]
    rfl
  have hproj : Contract.project e s12 evs =
      { status := 0
        after := fun p => s12.mem.read8 p
        reads := Contract.dataBytes e false evs
        writes := Contract.dataBytes e true evs
        calls := []
        effects := []
        stack := 0
        steps := 12 } := by
    unfold Contract.project
    rw [hstatus, hcalls, hstk]
    rfl
  have hmem_final : ∀ p, s12.mem.read8 p =
      (s0.mem.write64 (addr a.out) (if ref m a then 1#64 else 0#64)).read8 p := by
    intro p; exact congrArg (fun mem => mem.read8 p) (hs12_mem.trans (hs11_mem.trans hs10_mem))
  have hunchanged : ∀ p, ¬spec.writable m a p → s12.mem.read8 p = m p := by
    intro p hnw
    rw [hmem_final p, write64_read8_outside s0.mem a.out _ p hfit_o hnw, hadm.memory p]
  have hret : Contract.Returned e s12 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact hs12_pc
    · exact hs12_sp
    · intro k hk1 hk2
      have hk0 : BitVec.ofNat 5 k ≠ 0#5 := by
        intro h; have := congrArg BitVec.toNat h; simp [Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
      have hk3 : BitVec.ofNat 5 k ≠ 3#5 := by
        intro h; have := congrArg BitVec.toNat h; simp [Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
      have hk4 : BitVec.ofNat 5 k ≠ 4#5 := by
        intro h; have := congrArg BitVec.toNat h; simp [Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
      have hk5 : BitVec.ofNat 5 k ≠ 5#5 := by
        intro h; have := congrArg BitVec.toNat h; simp [Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
      have hk6 : BitVec.ofNat 5 k ≠ 6#5 := by
        intro h; have := congrArg BitVec.toNat h; simp [Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
      have hk7 : BitVec.ofNat 5 k ≠ 7#5 := by
        intro h; have := congrArg BitVec.toNat h; simp [Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
      change s12.readReg64 (.gpr (BitVec.ofNat 5 k)) = s0.readReg64 (.gpr (BitVec.ofNat 5 k))
      rw [hs12_regs (BitVec.ofNat 5 k)]
      rw [hs11_regs_ne _ hk0, hs10_regs, hs9_regs_ne _ hk7, hs4_regs_keep _ hk3 hk4 hk5 hk6]
    · change s12.readReg64 (.gpr 18#5) = s0.readReg64 (.gpr 18#5)
      rw [hs12_regs 18#5]
      rw [hs11_regs_ne 18#5 (by decide), hs10_regs, hs9_regs_ne 18#5 (by decide),
        hs4_regs_keep 18#5 (by decide) (by decide) (by decide) (by decide)]
  exact ⟨s12, evs, hwalk, hevs_acc, hproj, rfl, hmem_final, hunchanged, hreads, hwrites, hret⟩

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a hentry ⟨hfix, hadm⟩
  obtain ⟨f, evs, hwalk, _, hproj, _hlen, hmem_final, hunchanged, hreads, hwrites, hret⟩ :=
    eval_fn e m a hentry hfix hadm
  have hfit_o : Fits a.out 8 := hentry.2.2.2.2.2.1
  have hres : spec.result m a 0 (fun p => f.mem.read8 p) := by
    refine ⟨rfl, ?_, ?_⟩
    · cases ref m a <;> decide
    · have hu : u64At (fun p => f.mem.read8 p) a.out =
          (if ref m a then 1#64 else 0#64).toNat := by
        have hm : (fun p => f.mem.read8 p) =
            (fun p => (e.state.mem.write64 (addr a.out) (if ref m a then 1#64 else 0#64)).read8 p) := by
          funext p; exact hmem_final p
        rw [hm]
        exact readLE_write64 e.state.mem a.out _ hfit_o
      rw [hu]
      cases ref m a <;> decide
  refine ⟨⟨f, Contract.project e f evs, ⟨evs, hwalk, rfl⟩⟩, ?_⟩
  rintro f' run ⟨evs', hwalk', rfl⟩
  obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk hwalk'
  rw [hproj]
  refine ⟨?_, hret⟩
  refine
    { result := hres
      writes := fun p hp => Or.inl (hwrites p hp)
      reads := fun p hp => Or.inl (hreads p hp)
      unchanged := fun p hnw _ _ => hunchanged p hnw
      rollback := fun hst _ _ => absurd rfl hst
      noFailedEffects := fun hst => absurd rfl hst
      calls := fun c hc => by simp at hc
      stack := Nat.zero_le _
      steps := by dsimp only [stepBound]; exact Nat.le_refl 12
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
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2 ⟨hfix1, hadm1⟩ ⟨hfix2, hadm2⟩ hpub _ hex1 hex2
  obtain ⟨_f1', evs1, hwalk1, hev1, hproj1, _hlen1, _, _, _, _, _⟩ := eval_fn e₁ m₁ a hent1 hfix1 hadm1
  obtain ⟨_f2', evs2, hwalk2, hev2, hproj2, _hlen2, _, _, _, _, _⟩ := eval_fn e₂ m₂ a hent2 hfix2 hadm2
  rcases hex1 with ⟨evs1', hw1', rfl⟩
  rcases hex2 with ⟨evs2', hw2', rfl⟩
  obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk1 hw1'
  obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk2 hw2'
  obtain ⟨hbase, htb, _heoff, hsb, _hpc, hsp, _hreg⟩ := hpub
  have hdb : ∀ b, Contract.dataBytes e₁ b evs1 = Contract.dataBytes e₂ b evs2 := fun b =>
    dataBytes_eq_of_accesses e₁ e₂ b evs1 evs2 (hev1.trans hev2.symm) hbase htb hsb hsp
  rw [hproj1, hproj2, hdb false, hdb true]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let a : Args := ⟨0x20000, 0x20100, 0x20200⟩
  let base : BitVec 64 := 0x1000#64
  let prog := Arm64.Program.ofWords base words0.toList
  let mem : Arm64.Memory :=
    { cells := fun p =>
        if h : base.toNat ≤ p.toNat ∧ p.toNat < base.toNat + prog.code.length then
          some (some Perm.rx, prog.code[p.toNat - base.toNat]'(by omega))
        else if (0x20000 ≤ p.toNat ∧ p.toNat < 0x20000 + 128) ∨
                (0x20100 ≤ p.toNat ∧ p.toNat < 0x20100 + 8) then
          some (some Perm.ro, 0#8)
        else if 0x20200 ≤ p.toNat ∧ p.toNat < 0x20200 + 8 then
          some (some Perm.rw, 0#8)
        else none }
  let regs0 : Arm64.RegFile :=
    (((Arm64.RegFile.empty.write 0#5 0x20000#64).write 1#5 0x20100#64).write 2#5 0x20200#64)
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
  have hlen : prog.code.length = 48 := by decide
  have hloaded : prog.CodeLoaded mem := by
    rw [Arm64.Program.CodeLoaded]
    refine ⟨by decide, by rw [hlen]; decide, fun i hi => ?_⟩
    have hi48 : i < 48 := by rw [← hlen]; exact hi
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
  · refine ⟨by decide, by decide, by decide, by unfold Fits a; decide,
      by unfold Fits a; decide, by unfold Fits a; decide,
      by unfold Apart a; left; decide, by unfold Apart a; left; decide⟩
  · refine
      { loaded := hloaded
        placed := by decide
        running := rfl
        pc := rfl
        memory := fun _ => rfl
        argCount := by decide
        argRegs := fun i hi => by
          have hi3 : i < 3 := hi
          rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
            simp [e, s, regs0, argReg, argsList, a, Arm64.State.readReg64,
              Arm64.RegFile.write, Arm64.RegFile.read]
        argFit := fun x hx => by
          simp [argsList, a] at hx
          rcases hx with rfl | rfl | rfl <;> decide
        spAligned := by decide
        stackBytes := rfl
        stackRoom := by decide
        stackApart := fun p hp => by simp [Contract.stack, e, s] at hp; omega
        dataApart := fun p hw hc => by
          change 0x20200 ≤ p.toNat ∧ p.toNat < 0x20200 + 8 at hw
          unfold Contract.image Within at hc
          dsimp only [e, base] at hc
          change 0x1000 ≤ p.toNat ∧ p.toNat < 0x1000 + 48 at hc
          omega
        stackPerm := fun p hp => by simp [Contract.stack, e, s] at hp; omega
        readPerm := fun p hp => by
          change (0x20000 ≤ p.toNat ∧ p.toNat < 0x20000 + 128) ∨
            (0x20100 ≤ p.toNat ∧ p.toNat < 0x20100 + 8) at hp
          have hnot_code : ¬(base.toNat ≤ p.toNat ∧ p.toNat < base.toNat + prog.code.length) := by
            rw [hlen]; change ¬(0x1000 ≤ p.toNat ∧ p.toNat < 0x1000 + 48); omega
          have hcell : mem.cells p = some (some Perm.ro, 0#8) := by
            dsimp only [mem]
            simp only [hnot_code, ↓reduceDIte, hp, ↓reduceIte]
          dsimp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
            Arm64.Memory.perm, Arm64.Memory.isLazyFree, e, s]
          rw [hcell]
          decide
        writePerm := fun p hp => by
          change 0x20200 ≤ p.toNat ∧ p.toNat < 0x20200 + 8 at hp
          have hnot_code : ¬(base.toNat ≤ p.toNat ∧ p.toNat < base.toNat + prog.code.length) := by
            rw [hlen]; change ¬(0x1000 ≤ p.toNat ∧ p.toNat < 0x1000 + 48); omega
          have hnot_ro : ¬((0x20000 ≤ p.toNat ∧ p.toNat < 0x20000 + 128) ∨
              (0x20100 ≤ p.toNat ∧ p.toNat < 0x20100 + 8)) := by omega
          have hcell : mem.cells p = some (some Perm.rw, 0#8) := by
            dsimp only [mem]
            simp only [hnot_code, ↓reduceDIte, hnot_ro, ↓reduceIte, hp, and_self]
          dsimp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm,
            Arm64.Memory.allNoLazyFree, Arm64.Memory.perm, Arm64.Memory.isLazyFree, e, s]
          rw [hcell]
          decide }

end Lantern.Proofs.ARM64.lantern_is_slashable_validator

namespace Lantern.ARM64.lantern_is_slashable_validator

abbrev machine : Lantern.Contract.Machine Lantern.Reference.IsSlashableValidator.Args :=
  Lantern.Proofs.ARM64.lantern_is_slashable_validator.machine

abbrev stepBound : Lantern.Reference.Memory → Lantern.Reference.IsSlashableValidator.Args → Nat :=
  Lantern.Proofs.ARM64.lantern_is_slashable_validator.stepBound

theorem equal : Lantern.Reference.IsSlashableValidator.spec.Equal .arm64 stepBound machine :=
  Lantern.Proofs.ARM64.lantern_is_slashable_validator.equal

theorem publicTrace : Lantern.Reference.IsSlashableValidator.spec.PublicTrace machine :=
  Lantern.Proofs.ARM64.lantern_is_slashable_validator.publicTrace

theorem nonVacuity :
    ∃ e m a, Lantern.Reference.IsSlashableValidator.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.ARM64.lantern_is_slashable_validator.nonVacuity

end Lantern.ARM64.lantern_is_slashable_validator
