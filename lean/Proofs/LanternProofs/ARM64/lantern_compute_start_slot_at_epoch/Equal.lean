import LanternReference.ComputeStartSlotAtEpoch
import LanternModels.ARM64.lantern_compute_start_slot_at_epochImage
import LanternProofs.ARM64.Contract
import LanternProofs.ARM64.Helpers

/-!
Formal verification of `lantern_compute_start_slot_at_epoch` on ARM64 (`Armv8.0-A`, AAPCS64)
across both presets (`mainnet`, `minimal`) and all 8 forks (`phase0`..`gloas`),
covering all 7 guarantee groups of `ARCHITECTURE.md` section 8.
-/
namespace Lantern.Proofs.ARM64.lantern_compute_start_slot_at_epoch

open Arm64
open Lantern.Models
open Lantern.Models.ARM64
open Lantern.Models.ARM64.lantern_compute_start_slot_at_epoch
open Lantern.Reference
open Lantern.Reference.ComputeStartSlotAtEpoch
open Lantern.Contract
open Lantern.Proofs.ARM64.Contract
open Lantern.Proofs.ARM64.Helpers

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 7

def presetWords : Preset → Array (BitVec 32)
  | .mainnet => words0
  | .minimal => words1

def presetBytes : Preset → ByteArray
  | .mainnet => bytes0
  | .minimal => bytes1

private theorem presetWords_size (p : Preset) : (presetWords p).size = 9 := by
  cases p <;> decide

private theorem presetBytes_size (p : Preset) : (presetBytes p).size = 36 := by
  cases p <;> decide

def mkEv (i : Arm64.Instr) (s : Arm64.State) : Event :=
  { pc := s.pc
    low := s.sp
    accesses := dataAccesses i s
    target := if isCall i then some s.pc else none }

def HasImage (e : Contract.Env) (v : Variant) : Prop :=
  e.prog = Arm64.Program.ofWords e.base (presetWords v.preset).toList ∧
  e.textBytes = (presetBytes v.preset).size ∧
  e.entryOffset = 0 ∧
  e.mkEvent = mkEv

def fixEnv (e : Contract.Env) : Prop :=
  ∃ v ∈ variants, HasImage e v

def PresetMatch (e : Contract.Env) (p : Preset) : Prop :=
  ∃ v ∈ variants, v.preset = p ∧ HasImage e v

def machine : Lantern.Contract.Machine Args :=
  let base := Lantern.Proofs.ARM64.Contract.machine spec argList fixEnv
  { base with admissible := fun e m a => base.admissible e m a ∧ PresetMatch e a.preset }

/-! ## Concrete instructions & decodes -/

private def i0 : Arm64.Instr :=
  .ldr .W64 .X64 false (.gpr 2#5) (.Offset (.gpr 0#5) 0#64)
private def i1 (p : Preset) : Arm64.Instr :=
  .bitfield .W64 .UBFM (.gpr 3#5) (.gpr 2#5) (shiftLimit p) 63
private def i2 : Arm64.Instr :=
  .cbz .W64 true (.gpr 3#5) 20#64
private def i3 (p : Preset) : Arm64.Instr :=
  .bitfield .W64 .UBFM (.gpr 2#5) (.gpr 2#5) (shiftLimit p) (shiftLimit p - 1)
private def i4 : Arm64.Instr :=
  .str .X64 (.gpr 2#5) (.Offset (.gpr 1#5) 0#64)
private def i5 : Arm64.Instr :=
  .moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0
private def i6 : Arm64.Instr :=
  .ret (.gpr 30#5)
private def i7 : Arm64.Instr :=
  .moveWide .W64 .MOVZ (.gpr 0#5) 4#16 0
private def i8 : Arm64.Instr :=
  .ret (.gpr 30#5)

private theorem dec0 : Arm64.decode words0[0] = some i0 := by decide
private theorem dec0_m : Arm64.decode words1[0] = some i0 := by decide
private theorem dec1_0 : Arm64.decode words0[1] = some (i1 .mainnet) := by decide
private theorem dec1_1 : Arm64.decode words1[1] = some (i1 .minimal) := by decide
private theorem dec2 : Arm64.decode words0[2] = some i2 := by decide
private theorem dec2_m : Arm64.decode words1[2] = some i2 := by decide
private theorem dec3_0 : Arm64.decode words0[3] = some (i3 .mainnet) := by decide
private theorem dec3_1 : Arm64.decode words1[3] = some (i3 .minimal) := by decide
private theorem dec4 : Arm64.decode words0[4] = some i4 := by decide
private theorem dec4_m : Arm64.decode words1[4] = some i4 := by decide
private theorem dec5 : Arm64.decode words0[5] = some i5 := by decide
private theorem dec5_m : Arm64.decode words1[5] = some i5 := by decide
private theorem dec6 : Arm64.decode words0[6] = some i6 := by decide
private theorem dec6_m : Arm64.decode words1[6] = some i6 := by decide
private theorem dec7 : Arm64.decode words0[7] = some i7 := by decide
private theorem dec7_m : Arm64.decode words1[7] = some i7 := by decide
private theorem dec8 : Arm64.decode words0[8] = some i8 := by decide
private theorem dec8_m : Arm64.decode words1[8] = some i8 := by decide

private def expectedInstr (p : Preset) (idx : Nat) : Option Arm64.Instr :=
  if idx = 0 then some i0
  else if idx = 1 then some (i1 p)
  else if idx = 2 then some i2
  else if idx = 3 then some (i3 p)
  else if idx = 4 then some i4
  else if idx = 5 then some i5
  else if idx = 6 then some i6
  else if idx = 7 then some i7
  else if idx = 8 then some i8
  else none

private theorem decode_presetWord (p : Preset) (idx : Nat) (hidx : idx < 9) :
    Arm64.decode ((presetWords p)[idx]'(by rw [presetWords_size]; exact hidx)) =
      expectedInstr p idx := by
  cases p <;>
    rcases (by omega : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 ∨
                       idx = 5 ∨ idx = 6 ∨ idx = 7 ∨ idx = 8) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [presetWords, expectedInstr]; simp [dec0, dec0_m, dec1_0, dec1_1, dec2, dec2_m, dec3_0, dec3_1, dec4, dec4_m, dec5, dec5_m, dec6, dec6_m, dec7, dec7_m, dec8, dec8_m])

/-! ## Memory, permission, and arithmetic helpers -/

private theorem addr_add_nat (a k : Nat) (hfit : a + k < 2 ^ 64) :
    addr a + BitVec.ofNat 64 k = addr (a + k) := by
  apply BitVec.eq_of_toNat_eq
  simp [addr, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : a < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
    Nat.mod_eq_of_lt hfit]

private theorem within_of_add {a n j : Nat} (hfit : Fits a n) (hj : j < n) :
    Within a n (addr a + BitVec.ofNat 64 j) := by
  rw [addr_add_nat a j (by unfold Fits at hfit; omega)]
  dsimp only [Within, addr, Lantern.Reference.addr]
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit; omega)]
  omega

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
  simp only [Arm64.Memory.write64]
  repeat rw [write8_perm]

private theorem write64_isLazyFree (m : Arm64.Memory) (a p : BitVec 64) (v : BitVec 64)
    (hlf : m.isLazyFree p = false) :
    (m.write64 a v).isLazyFree p = false := by
  simp only [Arm64.Memory.write64]
  repeat apply write8_isLazyFree
  exact hlf

private theorem write64_read8_at (m : Arm64.Memory) (a : BitVec 64) (v : BitVec 64)
    (k : Nat) (hk : k < 8) :
    (m.write64 a v).read8 (a + BitVec.ofNat 64 k) = v.extractLsb' (8 * k) 8 := by
  have ne : ∀ i j : Nat, i < 8 → j < 8 → i ≠ j →
      a + BitVec.ofNat 64 i ≠ a + BitVec.ofNat 64 j := by
    intro i j hi hj hij heq
    have hsub := congrArg (fun x => (x - a).toNat) heq
    simp only [BitVec.add_comm a, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)] at hsub
    omega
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

/-! ## Per-instruction step lemmas -/

private theorem step_i0 (prog : Arm64.Program) (s : Arm64.State) (a : BitVec 64)
    (hx0 : s.readReg64 (.gpr 0#5) = a) (hcan : s.mem.canRead a 8 = true) :
    let s' := prog.evalInst i0 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr 2#5) = s.mem.read64 a ∧
    (∀ k : BitVec 5, k ≠ 2#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  simp only [Arm64.Program.evalInst, i0, Arm64.execInstWithSvc, execLdr, evalAddrMode,
    Arm64.Memory.readSized, hx0, BitVec.add_zero, hcan,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, Arm64.State.writeReg, Arm64.State.advancePC]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ (by decide) _

private theorem step_i1 (p : Preset) (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst (i1 p) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr 3#5) = s.readReg64 (.gpr 2#5) >>> shiftLimit p ∧
    (∀ k : BitVec 5, k ≠ 3#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heval : ∀ dst src, evalBitfield .W64 .UBFM dst src (shiftLimit p) 63 = src >>> shiftLimit p := by
    intro dst src; cases p <;> rfl
  simp only [Arm64.Program.evalInst, i1, Arm64.execInstWithSvc, execBitfield, heval,
    Arm64.State.writeReg, Arm64.State.advancePC]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ (by decide) _

private theorem step_i2_taken (prog : Arm64.Program) (s : Arm64.State)
    (hx3 : s.readReg64 (.gpr 3#5) ≠ 0#64) :
    let s' := prog.evalInst i2 s
    s'.pc = s.pc + 20#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have hcond : ((s.readReg64 (.gpr 3#5) == 0#64) != true) = true := by
    simp [hx3]
  simp only [Arm64.Program.evalInst, i2, Arm64.execInstWithSvc, Arm64.State.readReg,
    hcond, ↓reduceIte, Arm64.State.setPC]
  exact ⟨trivial, trivial, trivial, trivial, fun _ => rfl⟩

private theorem step_i2_fall (prog : Arm64.Program) (s : Arm64.State)
    (hx3 : s.readReg64 (.gpr 3#5) = 0#64) :
    let s' := prog.evalInst i2 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have hcond : ((s.readReg64 (.gpr 3#5) == 0#64) != true) = false := by
    simp [hx3]
  simp only [Arm64.Program.evalInst, i2, Arm64.execInstWithSvc, Arm64.State.readReg,
    hcond, Bool.false_eq_true, ↓reduceIte, Arm64.State.advancePC]
  exact ⟨trivial, trivial, trivial, trivial, fun _ => rfl⟩

private theorem step_i3 (p : Preset) (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst (i3 p) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr 2#5) = s.readReg64 (.gpr 2#5) <<< log2SlotsPerEpoch p ∧
    (∀ k : BitVec 5, k ≠ 2#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heval : ∀ dst src,
      evalBitfield .W64 .UBFM dst src (shiftLimit p) (shiftLimit p - 1) =
      src <<< log2SlotsPerEpoch p := by
    intro dst src; cases p <;> rfl
  simp only [Arm64.Program.evalInst, i3, Arm64.execInstWithSvc, execBitfield, heval,
    Arm64.State.writeReg, Arm64.State.advancePC]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ (by decide) _

private theorem step_i4 (prog : Arm64.Program) (s : Arm64.State) (a v : BitVec 64)
    (hx1 : s.readReg64 (.gpr 1#5) = a) (hx2 : s.readReg64 (.gpr 2#5) = v)
    (hcan : s.mem.canWrite a 8 = true) :
    let s' := prog.evalInst i4 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem.write64 a v ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  simp only [Arm64.Program.evalInst, i4, Arm64.execInstWithSvc, execStr, checkAddrSPAligned,
    checkRegSPAligned, evalAddrMode, AddrMode.baseReg, Arm64.MemWidth.bytes, Arm64.Memory.writeSized, hx1, hx2, BitVec.add_zero, hcan,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, Arm64.State.advancePC, Arm64.State.setMem]
  exact ⟨trivial, trivial, trivial, trivial, fun _ => rfl⟩

private theorem step_mov0 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i5 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr 0#5) = 0#64 ∧
    (∀ k : BitVec 5, k ≠ 0#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  simp only [Arm64.Program.evalInst, i5, Arm64.execInstWithSvc, execMoveWide,
    Arm64.State.writeReg, Arm64.State.advancePC]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ (by decide) _

private theorem step_mov4 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i7 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr 0#5) = 4#64 ∧
    (∀ k : BitVec 5, k ≠ 0#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  simp only [Arm64.Program.evalInst, i7, Arm64.execInstWithSvc, execMoveWide,
    Arm64.State.writeReg, Arm64.State.advancePC]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ (by decide) _

private theorem step_ret (i : Arm64.Instr) (hi : i = i6 ∨ i = i8) (prog : Arm64.Program)
    (s : Arm64.State) (target : BitVec 64) (hx30 : s.readReg64 (.gpr 30#5) = target) :
    let s' := prog.evalInst i s
    s'.pc = target ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  rcases hi with rfl | rfl <;>
  · simp only [Arm64.Program.evalInst, i6, i8, Arm64.execInstWithSvc, hx30, Arm64.State.setPC]
    exact ⟨trivial, trivial, trivial, trivial, fun _ => rfl⟩

/-! ## Execution & Guarantees -/

private theorem eval_fn (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hentry : spec.entry m a) (hadm : machine.admissible e m a) :
    ∃ f evs,
      DWalk e.prog e.mkEvent 0 e.state f evs ∧
      evs.flatMap Event.accesses =
        (if (u64At m a.epoch) >>> shiftLimit a.preset = 0 then
          [⟨false, addr a.epoch, 8⟩, ⟨true, addr a.out, 8⟩]
        else
          [⟨false, addr a.epoch, 8⟩]) ∧
      (Contract.project e f evs).calls = [] ∧
      (Contract.project e f evs).stack = 0 ∧
      (Contract.project e f evs).steps =
        (if (u64At m a.epoch) >>> shiftLimit a.preset = 0 then 7 else 5) ∧
      spec.Guarantees .arm64 stepBound (Contract.stack e) m a (Contract.project e f evs) ∧
      Contract.Returned e f := by
  rcases hadm with ⟨⟨⟨v, hv, hprog, htb, heoff, hmk⟩, hadm_base⟩,
    ⟨v', hv', hvp, hprog', htb', heoff', hmk'⟩⟩
  rcases hentry with ⟨_, _, hfit_ep, hfit_o, _⟩
  have hprog_eq : e.prog = Arm64.Program.ofWords e.base (presetWords a.preset).toList := by
    rw [← hvp]; exact hprog'
  have htb_eq : e.textBytes = (presetBytes a.preset).size := by
    rw [← hvp]; exact htb'
  let s0 := e.state
  have hload := hadm_base.loaded
  have hrun0 : s0.status = .Running := hadm_base.running
  have hpc0 : s0.pc = e.base := by simpa [heoff'] using hadm_base.pc
  have hx0 : s0.readReg64 (.gpr 0#5) = addr a.epoch := hadm_base.argRegs 0 (by simp [argList])
  have hx1 : s0.readReg64 (.gpr 1#5) = addr a.out := hadm_base.argRegs 1 (by simp [argList])
  have hcanR_ep : s0.mem.canRead (addr a.epoch) 8 = true := by
    apply canRead_of_pointwise
    intro j hj
    apply hadm_base.readPerm
    exact within_of_add hfit_ep hj
  have hcanW_o : s0.mem.canWrite (addr a.out) 8 = true := by
    apply canWrite_of_pointwise
    intro j hj
    exact (hadm_base.writePerm _ (within_of_add hfit_o hj)).2
  have hfetch_idx : ∀ mem (hmem_load : e.prog.CodeLoaded mem) (idx : Nat) (hidx : idx < 9) ins,
      expectedInstr a.preset idx = some ins →
      e.prog.fetchMem mem (e.base + BitVec.ofNat 64 (4 * idx)) = some ins := by
    intro mem hmem_load idx hidx ins hmatch
    have hdec := (decode_presetWord a.preset idx hidx).trans hmatch
    rw [← hdec, hprog_eq]
    exact fetch_word_at e.base (presetWords a.preset) mem (by rw [← hprog_eq]; exact hmem_load) ⟨idx, by rw [presetWords_size]; exact hidx⟩
  -- Step 0: ldr x2, [x0]
  have hfetch0 : e.prog.fetchMem s0.mem s0.pc = some i0 := by
    rw [hpc0]
    simpa [BitVec.mul_zero, BitVec.add_zero] using hfetch_idx s0.mem hload 0 (by decide) i0 rfl
  obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = e.prog.evalInst i0 s0 := ⟨_, rfl⟩
  obtain ⟨hs1_pc0, hs1_mem, hs1_run0, hs1_sp, hs1_x2_0, hs1_regs⟩ :=
    step_i0 e.prog s0 (addr a.epoch) hx0 hcanR_ep
  rw [← hs1_eq] at hs1_pc0 hs1_mem hs1_run0 hs1_sp hs1_x2_0 hs1_regs
  have hs1_run : s1.status = .Running := hs1_run0.trans hrun0
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * 1) := by
    rw [hs1_pc0, hpc0]
  have hs1_x2 : s1.readReg64 (.gpr 2#5) = BitVec.ofNat 64 (u64At m a.epoch) := by
    rw [hs1_x2_0]
    apply BitVec.eq_of_toNat_eq
    have hmem_fn : (fun p => s0.mem.read8 p) = m := funext hadm_base.memory
    rw [read64_eq_u64At s0.mem a.epoch hfit_ep, hmem_fn, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (u64At_lt m a.epoch)]
  -- Step 1: lsr x3, x2, #shiftLimit
  have hfetch1 : e.prog.fetchMem s1.mem s1.pc = some (i1 a.preset) := by
    rw [hs1_mem, hs1_pc]; exact hfetch_idx s0.mem hload 1 (by decide) (i1 a.preset) rfl
  obtain ⟨s2, hs2_eq⟩ : ∃ s2, s2 = e.prog.evalInst (i1 a.preset) s1 := ⟨_, rfl⟩
  obtain ⟨hs2_pc0, hs2_mem, hs2_run0, hs2_sp, hs2_x3_0, hs2_regs⟩ :=
    step_i1 a.preset e.prog s1
  rw [← hs2_eq] at hs2_pc0 hs2_mem hs2_run0 hs2_sp hs2_x3_0 hs2_regs
  have hs2_run : s2.status = .Running := hs2_run0.trans hs1_run
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * 2) := by
    rw [hs2_pc0, hs1_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs2_x3 : s2.readReg64 (.gpr 3#5) = BitVec.ofNat 64 ((u64At m a.epoch) >>> shiftLimit a.preset) := by
    rw [hs2_x3_0, hs1_x2]
    apply BitVec.eq_of_toNat_eq
    have h64 := u64At_lt m a.epoch
    have hlt_sh : (u64At m a.epoch) >>> shiftLimit a.preset < 2 ^ 64 := by
      rw [Nat.shiftRight_eq_div_pow]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) h64
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt h64, Nat.mod_eq_of_lt hlt_sh]
  have hs2_x2 : s2.readReg64 (.gpr 2#5) = BitVec.ofNat 64 (u64At m a.epoch) := by
    rw [hs2_regs 2#5 (by decide), hs1_x2]
  have hs2_x1 : s2.readReg64 (.gpr 1#5) = addr a.out := by
    rw [hs2_regs 1#5 (by decide), hs1_regs 1#5 (by decide), hx1]
  have hmem2 : s2.mem = s0.mem := hs2_mem.trans hs1_mem
  have hfetch2 : e.prog.fetchMem s2.mem s2.pc = some i2 := by
    rw [hmem2, hs2_pc]; exact hfetch_idx s0.mem hload 2 (by decide) i2 rfl
  have hev0 : (e.mkEvent i0 s0).accesses = [⟨false, addr a.epoch, 8⟩] := by
    rw [hmk']; simp [mkEv, i0, dataAccesses, evalAddrMode, hx0]
  have hev1 : (e.mkEvent (i1 a.preset) s1).accesses = [] := by
    rw [hmk']; simp [mkEv, i1, dataAccesses]
  have hev2 : (e.mkEvent i2 s2).accesses = [] := by
    rw [hmk']; simp [mkEv, i2, dataAccesses]
  have href_eq := ref_eq_if a.preset (u64At m a.epoch) (u64At_lt m a.epoch)
  by_cases hzero : (u64At m a.epoch) >>> shiftLimit a.preset = 0
  · -- Non-overflow path
    have hx3_zero : s2.readReg64 (.gpr 3#5) = 0#64 := by
      rw [hs2_x3, hzero]
    obtain ⟨s3, hs3_eq⟩ : ∃ s3, s3 = e.prog.evalInst i2 s2 := ⟨_, rfl⟩
    obtain ⟨hs3_pc0, hs3_mem, hs3_run0, hs3_sp, hs3_regs⟩ := step_i2_fall e.prog s2 hx3_zero
    rw [← hs3_eq] at hs3_pc0 hs3_mem hs3_run0 hs3_sp hs3_regs
    have hs3_run : s3.status = .Running := hs3_run0.trans hs2_run
    have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (4 * 3) := by
      rw [hs3_pc0, hs2_pc, BitVec.add_assoc]
      exact congrArg (e.base + ·) (by decide)
    have hmem3 : s3.mem = s0.mem := hs3_mem.trans hmem2
    -- Step 3: lsl x2, x2, #log2SlotsPerEpoch
    have hfetch3 : e.prog.fetchMem s3.mem s3.pc = some (i3 a.preset) := by
      rw [hmem3, hs3_pc]; exact hfetch_idx s0.mem hload 3 (by decide) (i3 a.preset) rfl
    obtain ⟨s4, hs4_eq⟩ : ∃ s4, s4 = e.prog.evalInst (i3 a.preset) s3 := ⟨_, rfl⟩
    obtain ⟨hs4_pc0, hs4_mem, hs4_run0, hs4_sp, hs4_x2_0, hs4_regs⟩ :=
      step_i3 a.preset e.prog s3
    rw [← hs4_eq] at hs4_pc0 hs4_mem hs4_run0 hs4_sp hs4_x2_0 hs4_regs
    have hs4_run : s4.status = .Running := hs4_run0.trans hs3_run
    have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (4 * 4) := by
      rw [hs4_pc0, hs3_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have href_some : ref a.preset (u64At m a.epoch) = some ((u64At m a.epoch) <<< log2SlotsPerEpoch a.preset) := by
      rw [href_eq, ite_eq_left hzero]
    have hslot_lt : (u64At m a.epoch) <<< log2SlotsPerEpoch a.preset < 2 ^ 64 :=
      ref_lt (u64At_lt m a.epoch) href_some
    have hs4_x2 : s4.readReg64 (.gpr 2#5) =
        BitVec.ofNat 64 ((u64At m a.epoch) <<< log2SlotsPerEpoch a.preset) := by
      rw [hs4_x2_0, hs3_regs 2#5, hs2_x2]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (u64At_lt m a.epoch), Nat.mod_eq_of_lt hslot_lt]
    have hs4_x1 : s4.readReg64 (.gpr 1#5) = addr a.out := by
      rw [hs4_regs 1#5 (by decide), hs3_regs 1#5, hs2_x1]
    have hmem4 : s4.mem = s0.mem := hs4_mem.trans hmem3
    -- Step 4: str x2, [x1]
    have hfetch4 : e.prog.fetchMem s4.mem s4.pc = some i4 := by
      rw [hmem4, hs4_pc]; exact hfetch_idx s0.mem hload 4 (by decide) i4 rfl
    have hcanW_4 : s4.mem.canWrite (addr a.out) 8 = true := by rw [hmem4]; exact hcanW_o
    obtain ⟨s5, hs5_eq⟩ : ∃ s5, s5 = e.prog.evalInst i4 s4 := ⟨_, rfl⟩
    obtain ⟨hs5_pc0, hs5_mem0, hs5_run0, hs5_sp, hs5_regs⟩ :=
      step_i4 e.prog s4 (addr a.out)
        (BitVec.ofNat 64 ((u64At m a.epoch) <<< log2SlotsPerEpoch a.preset))
        hs4_x1 hs4_x2 hcanW_4
    rw [← hs5_eq] at hs5_pc0 hs5_mem0 hs5_run0 hs5_sp hs5_regs
    have hs5_run : s5.status = .Running := hs5_run0.trans hs4_run
    have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (4 * 5) := by
      rw [hs5_pc0, hs4_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs5_mem : s5.mem = s0.mem.write64 (addr a.out)
        (BitVec.ofNat 64 ((u64At m a.epoch) <<< log2SlotsPerEpoch a.preset)) := by
      rw [hs5_mem0, hmem4]
    have hs5_loaded : e.prog.CodeLoaded s5.mem := by
      have hload' := hload
      rw [Arm64.Program.CodeLoaded] at hload' ⊢
      refine ⟨hload'.1, hload'.2.1, fun idx hidx => ?_⟩
      have hcl := hload'.2.2 idx hidx
      have hnot : ¬Within a.out 8 (e.prog.base + BitVec.ofNat 64 idx) := by
        intro hw
        apply hadm_base.dataApart (e.prog.base + BitVec.ofNat 64 idx) hw
        have hlen : e.prog.code.length = e.textBytes := by
          rw [hprog_eq, htb_eq, ofWords_code_length]
          cases a.preset <;> decide
        have hpb : e.prog.base = e.base := by rw [hprog_eq]; rfl
        rw [Contract.image, Within, ← hlen, ← hpb]
        have hadd_lt : (e.prog.base + BitVec.ofNat 64 idx).toNat = e.prog.base.toNat + idx := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64),
            Nat.mod_eq_of_lt (by have := hload'.2.1; omega)]
        rw [hadd_lt]
        exact ⟨Nat.le_add_right _ _, by omega⟩
      rw [hs5_mem]
      refine ⟨?_, ?_, ?_⟩
      · change (s0.mem.write64 (addr a.out) _).read8 _ = _
        rw [write64_read8_outside s0.mem a.out _ _ hfit_o hnot]; exact hcl.1
      · change (s0.mem.write64 (addr a.out) _).perm _ = _
        rw [write64_perm]; exact hcl.2.1
      · change (s0.mem.write64 (addr a.out) _).isLazyFree _ = false
        rw [write64_isLazyFree s0.mem _ _ _ hcl.2.2]
    -- Step 5: mov x0, #0
    have hfetch5 : e.prog.fetchMem s5.mem s5.pc = some i5 := by
      rw [hs5_pc]; exact hfetch_idx s5.mem hs5_loaded 5 (by decide) i5 rfl
    obtain ⟨s6, hs6_eq⟩ : ∃ s6, s6 = e.prog.evalInst i5 s5 := ⟨_, rfl⟩
    obtain ⟨hs6_pc0, hs6_mem, hs6_run0, hs6_sp, hs6_x0, hs6_regs⟩ := step_mov0 e.prog s5
    rw [← hs6_eq] at hs6_pc0 hs6_mem hs6_run0 hs6_sp hs6_x0 hs6_regs
    have hs6_run : s6.status = .Running := hs6_run0.trans hs5_run
    have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (4 * 6) := by
      rw [hs6_pc0, hs5_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs6_x30 : s6.readReg64 (.gpr 30#5) = Contract.ret e := by
      change s6.readReg64 (.gpr 30#5) = s0.readReg64 (.gpr 30#5)
      rw [hs6_regs 30#5 (by decide), hs5_regs 30#5, hs4_regs 30#5 (by decide),
        hs3_regs 30#5, hs2_regs 30#5 (by decide), hs1_regs 30#5 (by decide)]
    -- Step 6: ret
    have hfetch6 : e.prog.fetchMem s6.mem s6.pc = some i6 := by
      rw [hs6_mem, hs6_pc]; exact hfetch_idx s5.mem hs5_loaded 6 (by decide) i6 rfl
    obtain ⟨s7, hs7_eq⟩ : ∃ s7, s7 = e.prog.evalInst i6 s6 := ⟨_, rfl⟩
    obtain ⟨hs7_pc, hs7_mem, hs7_run0, hs7_sp, hs7_regs⟩ :=
      step_ret i6 (Or.inl rfl) e.prog s6 (Contract.ret e) hs6_x30
    rw [← hs7_eq] at hs7_pc hs7_mem hs7_run0 hs7_sp hs7_regs
    let evs : List Event :=
      [e.mkEvent i0 s0, e.mkEvent (i1 a.preset) s1, e.mkEvent i2 s2,
       e.mkEvent (i3 a.preset) s3, e.mkEvent i4 s4, e.mkEvent i5 s5, e.mkEvent i6 s6]
    have hwalk : DWalk e.prog e.mkEvent 0 e.state s7 evs := by
      refine dwalk_flat_step hrun0 hfetch0 rfl rfl ?_
      rw [← hs1_eq]; refine dwalk_flat_step hs1_run hfetch1 rfl (by cases a.preset <;> rfl) ?_
      rw [← hs2_eq]; refine dwalk_flat_step hs2_run hfetch2 rfl rfl ?_
      rw [← hs3_eq]; refine dwalk_flat_step hs3_run hfetch3 rfl (by cases a.preset <;> rfl) ?_
      rw [← hs4_eq]; refine dwalk_flat_step hs4_run hfetch4 rfl rfl ?_
      rw [← hs5_eq]; refine dwalk_flat_step hs5_run hfetch5 rfl rfl ?_
      rw [← hs6_eq, hs7_eq]
      exact .last hs6_run hfetch6 rfl (by rw [← hs7_eq, hs7_run0, hs6_run])
    have hev3 : (e.mkEvent (i3 a.preset) s3).accesses = [] := by
      rw [hmk']; simp [mkEv, i3, dataAccesses]
    have hev4 : (e.mkEvent i4 s4).accesses = [⟨true, addr a.out, 8⟩] := by
      rw [hmk']; simp [mkEv, i4, dataAccesses, evalAddrMode, hs4_x1]
    have hev5 : (e.mkEvent i5 s5).accesses = [] := by
      rw [hmk']; simp [mkEv, i5, dataAccesses]
    have hev6 : (e.mkEvent i6 s6).accesses = [] := by
      rw [hmk']; simp [mkEv, i6, dataAccesses]
    have hevs_acc : evs.flatMap Event.accesses =
        [⟨false, addr a.epoch, 8⟩, ⟨true, addr a.out, 8⟩] := by
      simp [evs, hev0, hev1, hev2, hev3, hev4, hev5, hev6]
    have hcalls : Contract.calls e evs = [] := by
      apply calls_eq_nil_of_all
      intro ev hev
      simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (rw [hmk']; rfl)
    have hstk : Contract.stackUse e evs = 0 := by
      apply stackUse_eq_zero_of_sp
      intro ev hev
      simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hmk']; rfl
      · rw [hmk']; exact hs1_sp
      · rw [hmk']; exact hs2_sp.trans hs1_sp
      · rw [hmk']; exact hs3_sp.trans (hs2_sp.trans hs1_sp)
      · rw [hmk']; exact hs4_sp.trans (hs3_sp.trans (hs2_sp.trans hs1_sp))
      · rw [hmk']; exact hs5_sp.trans (hs4_sp.trans (hs3_sp.trans (hs2_sp.trans hs1_sp)))
      · rw [hmk']; exact hs6_sp.trans (hs5_sp.trans (hs4_sp.trans (hs3_sp.trans (hs2_sp.trans hs1_sp))))
    have hs7_x0 : (s7.readReg64 (argReg 0)).toNat = 0 := by
      change (s7.readReg64 (.gpr 0#5)).toNat = 0
      rw [hs7_regs 0#5, hs6_x0]; rfl
    have hs7_mem : s7.mem = s5.mem := hs7_mem.trans hs6_mem
    have hguar : spec.Guarantees .arm64 stepBound (Contract.stack e) m a (Contract.project e s7 evs) := by
      refine
        { result := ?_
          writes := ?_
          reads := ?_
          unchanged := ?_
          rollback := fun hst => by simp [Contract.project, hs7_x0] at hst
          noFailedEffects := fun _ => rfl
          calls := fun c hc => by simp [Contract.project, hcalls] at hc
          stack := by simp [Contract.project, hstk]
          steps := by simp [Contract.project, evs, stepBound]
          effects := rfl }
      · dsimp only [spec, Contract.project]
        rw [href_some]
        refine ⟨by simp [hs7_x0, Status.OK], hslot_lt, ?_⟩
        rw [hs7_mem, hs5_mem]
        have hle := readLE_write64 s0.mem a.out
          (BitVec.ofNat 64 ((u64At m a.epoch) <<< log2SlotsPerEpoch a.preset)) hfit_o
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hslot_lt] at hle
        exact hle
      · intro p hp
        dsimp only [Contract.project, Contract.dataBytes] at hp
        rw [hevs_acc] at hp
        simp only [List.mem_filter, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false,
          DataAccess.addresses, List.mem_map, List.mem_range, Bool.and_eq_true] at hp
        rcases hp.1 with ⟨acc, ⟨hacc, hwrite⟩, j, hj, rfl⟩
        rcases hacc with rfl | rfl
        · simp at hwrite
        · exact Or.inl (within_of_add hfit_o hj)
      · intro p hp
        dsimp only [Contract.project, Contract.dataBytes] at hp
        rw [hevs_acc] at hp
        simp only [List.mem_filter, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false,
          DataAccess.addresses, List.mem_map, List.mem_range, Bool.and_eq_true] at hp
        rcases hp.1 with ⟨acc, ⟨hacc, hwrite⟩, j, hj, rfl⟩
        rcases hacc with rfl | rfl
        · exact Or.inl (within_of_add hfit_ep hj)
        · simp at hwrite
      · intro p hnw _ _
        dsimp only [Contract.project]
        rw [hs7_mem, hs5_mem, write64_read8_outside s0.mem a.out _ p hfit_o hnw, hadm_base.memory p]
    have hret : Contract.Returned e s7 := by
      refine ⟨hs7_pc, hs7_sp.trans (hs6_sp.trans (hs5_sp.trans (hs4_sp.trans (hs3_sp.trans (hs2_sp.trans hs1_sp))))), ?_, ?_⟩
      · intro k hk1 hk2
        have hk0 : BitVec.ofNat 5 k ≠ 0#5 := by
          intro h; have := congrArg BitVec.toNat h; simp [Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
        have hk2' : BitVec.ofNat 5 k ≠ 2#5 := by
          intro h; have := congrArg BitVec.toNat h; simp [Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
        have hk3 : BitVec.ofNat 5 k ≠ 3#5 := by
          intro h; have := congrArg BitVec.toNat h; simp [Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
        change s7.readReg64 (.gpr (BitVec.ofNat 5 k)) = s0.readReg64 (.gpr (BitVec.ofNat 5 k))
        rw [hs7_regs _, hs6_regs _ hk0, hs5_regs _, hs4_regs _ hk2', hs3_regs _,
          hs2_regs _ hk3, hs1_regs _ hk2']
      · change s7.readReg64 (.gpr 18#5) = s0.readReg64 (.gpr 18#5)
        rw [hs7_regs 18#5, hs6_regs 18#5 (by decide), hs5_regs 18#5, hs4_regs 18#5 (by decide),
          hs3_regs 18#5, hs2_regs 18#5 (by decide), hs1_regs 18#5 (by decide)]
    exact ⟨s7, evs, hwalk, by simpa [hzero] using hevs_acc, hcalls, hstk,
      by simp [Contract.project, evs, hzero], hguar, hret⟩
  · -- Overflow path
    have hx3_nz : s2.readReg64 (.gpr 3#5) ≠ 0#64 := by
      rw [hs2_x3]
      intro heq
      have h64 := u64At_lt m a.epoch
      have hlt_sh : (u64At m a.epoch) >>> shiftLimit a.preset < 2 ^ 64 := by
        rw [Nat.shiftRight_eq_div_pow]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) h64
      have hnat := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_sh] at hnat
      exact hzero hnat
    obtain ⟨s3, hs3_eq⟩ : ∃ s3, s3 = e.prog.evalInst i2 s2 := ⟨_, rfl⟩
    obtain ⟨hs3_pc0, hs3_mem, hs3_run0, hs3_sp, hs3_regs⟩ := step_i2_taken e.prog s2 hx3_nz
    rw [← hs3_eq] at hs3_pc0 hs3_mem hs3_run0 hs3_sp hs3_regs
    have hs3_run : s3.status = .Running := hs3_run0.trans hs2_run
    have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (4 * 7) := by
      rw [hs3_pc0, hs2_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hmem3 : s3.mem = s0.mem := hs3_mem.trans hmem2
    -- Step 3 (word 7): mov x0, #4
    have hfetch7 : e.prog.fetchMem s3.mem s3.pc = some i7 := by
      rw [hmem3, hs3_pc]; exact hfetch_idx s0.mem hload 7 (by decide) i7 rfl
    obtain ⟨s4, hs4_eq⟩ : ∃ s4, s4 = e.prog.evalInst i7 s3 := ⟨_, rfl⟩
    obtain ⟨hs4_pc0, hs4_mem, hs4_run0, hs4_sp, hs4_x0, hs4_regs⟩ := step_mov4 e.prog s3
    rw [← hs4_eq] at hs4_pc0 hs4_mem hs4_run0 hs4_sp hs4_x0 hs4_regs
    have hs4_run : s4.status = .Running := hs4_run0.trans hs3_run
    have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (4 * 8) := by
      rw [hs4_pc0, hs3_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hmem4 : s4.mem = s0.mem := hs4_mem.trans hmem3
    have hs4_x30 : s4.readReg64 (.gpr 30#5) = Contract.ret e := by
      change s4.readReg64 (.gpr 30#5) = s0.readReg64 (.gpr 30#5)
      rw [hs4_regs 30#5 (by decide), hs3_regs 30#5, hs2_regs 30#5 (by decide), hs1_regs 30#5 (by decide)]
    -- Step 4 (word 8): ret
    have hfetch8 : e.prog.fetchMem s4.mem s4.pc = some i8 := by
      rw [hmem4, hs4_pc]; exact hfetch_idx s0.mem hload 8 (by decide) i8 rfl
    obtain ⟨s5, hs5_eq⟩ : ∃ s5, s5 = e.prog.evalInst i8 s4 := ⟨_, rfl⟩
    obtain ⟨hs5_pc, hs5_mem, hs5_run0, hs5_sp, hs5_regs⟩ :=
      step_ret i8 (Or.inr rfl) e.prog s4 (Contract.ret e) hs4_x30
    rw [← hs5_eq] at hs5_pc hs5_mem hs5_run0 hs5_sp hs5_regs
    let evs : List Event :=
      [e.mkEvent i0 s0, e.mkEvent (i1 a.preset) s1, e.mkEvent i2 s2,
       e.mkEvent i7 s3, e.mkEvent i8 s4]
    have hwalk : DWalk e.prog e.mkEvent 0 e.state s5 evs := by
      refine dwalk_flat_step hrun0 hfetch0 rfl rfl ?_
      rw [← hs1_eq]; refine dwalk_flat_step hs1_run hfetch1 rfl (by cases a.preset <;> rfl) ?_
      rw [← hs2_eq]; refine dwalk_flat_step hs2_run hfetch2 rfl rfl ?_
      rw [← hs3_eq]; refine dwalk_flat_step hs3_run hfetch7 rfl rfl ?_
      rw [← hs4_eq, hs5_eq]
      exact .last hs4_run hfetch8 rfl (by rw [← hs5_eq, hs5_run0, hs4_run])
    have hev7 : (e.mkEvent i7 s3).accesses = [] := by
      rw [hmk']; simp [mkEv, i7, dataAccesses]
    have hev8 : (e.mkEvent i8 s4).accesses = [] := by
      rw [hmk']; simp [mkEv, i8, dataAccesses]
    have hevs_acc : evs.flatMap Event.accesses = [⟨false, addr a.epoch, 8⟩] := by
      simp [evs, hev0, hev1, hev2, hev7, hev8]
    have hcalls : Contract.calls e evs = [] := by
      apply calls_eq_nil_of_all
      intro ev hev
      simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl <;> (rw [hmk']; rfl)
    have hstk : Contract.stackUse e evs = 0 := by
      apply stackUse_eq_zero_of_sp
      intro ev hev
      simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl
      · rw [hmk']; rfl
      · rw [hmk']; exact hs1_sp
      · rw [hmk']; exact hs2_sp.trans hs1_sp
      · rw [hmk']; exact hs3_sp.trans (hs2_sp.trans hs1_sp)
      · rw [hmk']; exact hs4_sp.trans (hs3_sp.trans (hs2_sp.trans hs1_sp))
    have hs5_x0 : (s5.readReg64 (argReg 0)).toNat = 4 := by
      change (s5.readReg64 (.gpr 0#5)).toNat = 4
      rw [hs5_regs 0#5, hs4_x0]; rfl
    have hs5_mem_eq : s5.mem = s0.mem := hs5_mem.trans hmem4
    have href_none : ref a.preset (u64At m a.epoch) = none := by
      rw [href_eq, ite_eq_right hzero]
    have hguar : spec.Guarantees .arm64 stepBound (Contract.stack e) m a (Contract.project e s5 evs) := by
      refine
        { result := by dsimp only [spec, Contract.project]; rw [href_none, hs5_x0]; rfl
          writes := ?_
          reads := ?_
          unchanged := fun p _ _ _ => by
            dsimp only [Contract.project]; rw [hs5_mem_eq, hadm_base.memory p]
          rollback := fun _ p _ => by
            dsimp only [Contract.project]; rw [hs5_mem_eq, hadm_base.memory p]
          noFailedEffects := fun _ => rfl
          calls := fun c hc => by simp [Contract.project, hcalls] at hc
          stack := by simp [Contract.project, hstk]
          steps := by simp [Contract.project, evs, stepBound]
          effects := rfl }
      · intro p hp
        dsimp only [Contract.project, Contract.dataBytes] at hp
        rw [hevs_acc] at hp
        simp at hp
      · intro p hp
        dsimp only [Contract.project, Contract.dataBytes] at hp
        rw [hevs_acc] at hp
        simp only [List.mem_filter, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false,
          DataAccess.addresses, List.mem_map, List.mem_range, Bool.and_eq_true] at hp
        rcases hp.1 with ⟨acc, ⟨rfl, _⟩, j, hj, rfl⟩
        exact Or.inl (within_of_add hfit_ep hj)
    have hret : Contract.Returned e s5 := by
      refine ⟨hs5_pc, hs5_sp.trans (hs4_sp.trans (hs3_sp.trans (hs2_sp.trans hs1_sp))), ?_, ?_⟩
      · intro k hk1 hk2
        have hk0 : BitVec.ofNat 5 k ≠ 0#5 := by
          intro h; have := congrArg BitVec.toNat h; simp [Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
        have hk2' : BitVec.ofNat 5 k ≠ 2#5 := by
          intro h; have := congrArg BitVec.toNat h; simp [Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
        have hk3 : BitVec.ofNat 5 k ≠ 3#5 := by
          intro h; have := congrArg BitVec.toNat h; simp [Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
        change s5.readReg64 (.gpr (BitVec.ofNat 5 k)) = s0.readReg64 (.gpr (BitVec.ofNat 5 k))
        rw [hs5_regs _, hs4_regs _ hk0, hs3_regs _, hs2_regs _ hk3, hs1_regs _ hk2']
      · change s5.readReg64 (.gpr 18#5) = s0.readReg64 (.gpr 18#5)
        rw [hs5_regs 18#5, hs4_regs 18#5 (by decide), hs3_regs 18#5, hs2_regs 18#5 (by decide),
          hs1_regs 18#5 (by decide)]
    exact ⟨s5, evs, hwalk, by simpa [hzero] using hevs_acc, hcalls, hstk,
      by simp [Contract.project, evs, hzero], hguar, hret⟩

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a hentry hadm
  obtain ⟨f, evs, hwalk, _, _, _, _, hguar, hret⟩ := eval_fn e m a hentry hadm
  refine ⟨⟨f, Contract.project e f evs, ⟨evs, hwalk, rfl⟩⟩, ?_⟩
  rintro f' run ⟨evs', hwalk', rfl⟩
  obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk hwalk'
  exact ⟨hguar, hret⟩

private theorem u64At_eq_of_readable_eq {m1 m2 : Lantern.Reference.Memory} {a : Args}
    (h : ∀ p, spec.readable m1 a p → ¬spec.secret m1 a p → m1 p = m2 p)
    (hfit : Fits a.epoch 8) :
    u64At m1 a.epoch = u64At m2 a.epoch := by
  have hbyte : ∀ j < 8, byteAt m1 (a.epoch + j) = byteAt m2 (a.epoch + j) := by
    intro j hj
    unfold byteAt
    congr 1
    exact h (addr (a.epoch + j)) (by
      change Within a.epoch 8 (addr (a.epoch + j))
      have hbound : a.epoch + 8 ≤ 2 ^ 64 := hfit
      simp only [Within, addr, Lantern.Reference.addr, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega)]
      omega) (by simp [spec])
  simp only [u64At, readLE, Nat.add_assoc]
  have h0 : byteAt m1 a.epoch = byteAt m2 a.epoch := hbyte 0 (by omega)
  rw [h0, hbyte 1 (by omega), hbyte 2 (by omega), hbyte 3 (by omega),
      hbyte 4 (by omega), hbyte 5 (by omega), hbyte 6 (by omega), hbyte 7 (by omega)]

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
  intro (e₁ : Contract.Env) (e₂ : Contract.Env) m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2 hadm1 hadm2 hpub hmem hex1 hex2
  obtain ⟨f1', evs1, hwalk1, hev1, hc1, hstk1, hs1, _, _⟩ := eval_fn e₁ m₁ a hent1 hadm1
  obtain ⟨f2', evs2, hwalk2, hev2, hc2, hstk2, hs2, _, _⟩ := eval_fn e₂ m₂ a hent2 hadm2
  rcases hex1 with ⟨evs1', hw1', rfl⟩
  rcases hex2 with ⟨evs2', hw2', rfl⟩
  obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk1 hw1'
  obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk2 hw2'
  have hep_eq : u64At m₁ a.epoch = u64At m₂ a.epoch :=
    u64At_eq_of_readable_eq hmem hent1.2.2.1
  obtain ⟨hbase, htb, _heoff, hsb, _hpc, hsp, _hreg⟩ := hpub
  have hacc_eq : evs1.flatMap Contract.Event.accesses = evs2.flatMap Contract.Event.accesses := by
    rw [hev1, hev2, hep_eq]
  have hdb : ∀ b, Contract.dataBytes e₁ b evs1 = Contract.dataBytes e₂ b evs2 := fun b =>
    dataBytes_eq_of_accesses e₁ e₂ b evs1 evs2 hacc_eq hbase htb hsb hsp
  change Contract.calls e₁ evs1 = [] at hc1
  change Contract.calls e₂ evs2 = [] at hc2
  change evs1.length = _ at hs1
  change evs2.length = _ at hs2
  dsimp only [Contract.project]
  rw [hdb false, hdb true, hc1, hc2, hs1, hs2, hep_eq]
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
  have hlen : prog.code.length = 36 := by decide
  have hloaded : prog.CodeLoaded mem := by
    rw [Arm64.Program.CodeLoaded]
    refine ⟨by decide, by rw [hlen]; decide, fun i hi => ?_⟩
    have hi36 : i < 36 := by rw [← hlen]; exact hi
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
  have hv0 : ⟨none, .mainnet, some .phase0, 0⟩ ∈ variants := by decide
  have himg0 : HasImage e ⟨none, .mainnet, some .phase0, 0⟩ :=
    ⟨rfl, rfl, rfl, rfl⟩
  refine ⟨e, fun p => mem.read8 p, a,
    ⟨by decide, by decide, by unfold Fits a; decide, by unfold Fits a; decide,
      by unfold Apart; dsimp only [a]; omega⟩,
    ⟨⟨⟨_, hv0, himg0⟩, ?_⟩, ⟨_, hv0, rfl, himg0⟩⟩⟩
  refine
    { loaded := hloaded
      placed := by rw [show e.textBytes = 36 from rfl]; decide
      running := rfl
      pc := rfl
      memory := fun _ => rfl
      argCount := by decide
      argRegs := fun i hi => by
        have hi2 : i < 2 := hi
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
          simp [e, s, regs0, argReg, argList, a, Arm64.State.readReg64,
            Arm64.RegFile.write, Arm64.RegFile.read]
      argFit := fun x hx => by
        simp [argList, a] at hx
        rcases hx with rfl | rfl <;> decide
      spAligned := by decide
      stackBytes := rfl
      stackRoom := by decide
      stackApart := fun p hp => by simp [Contract.stack, e, s] at hp; omega
      dataApart := fun p hw hc => by
        change 0x20100 ≤ p.toNat ∧ p.toNat < 0x20100 + 8 at hw
        unfold Contract.image Within at hc
        dsimp only [e, base] at hc
        change 0x1000 ≤ p.toNat ∧ p.toNat < 0x1000 + 36 at hc
        omega
      stackPerm := fun p hp => by simp [Contract.stack, e, s] at hp; omega
      readPerm := fun p hp => by
        change 0x20000 ≤ p.toNat ∧ p.toNat < 0x20000 + 8 at hp
        have hnot_code : ¬(base.toNat ≤ p.toNat ∧ p.toNat < base.toNat + prog.code.length) := by
          rw [hlen]; change ¬(0x1000 ≤ p.toNat ∧ p.toNat < 0x1000 + 36); omega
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
          rw [hlen]; change ¬(0x1000 ≤ p.toNat ∧ p.toNat < 0x1000 + 36); omega
        have hnot_ro : ¬(0x20000 ≤ p.toNat ∧ p.toNat < 0x20000 + 8) := by omega
        have hcell : mem.cells p = some (some Perm.rw, 0#8) := by
          dsimp only [mem]
          simp [hnot_code, hnot_ro, hp]
        dsimp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm,
          Arm64.Memory.allNoLazyFree, Arm64.Memory.perm, Arm64.Memory.isLazyFree, e, s]
        rw [hcell]
        decide }

end Lantern.Proofs.ARM64.lantern_compute_start_slot_at_epoch

namespace Lantern.ARM64.lantern_compute_start_slot_at_epoch

abbrev machine : Lantern.Contract.Machine Lantern.Reference.ComputeStartSlotAtEpoch.Args :=
  Lantern.Proofs.ARM64.lantern_compute_start_slot_at_epoch.machine

abbrev stepBound : Lantern.Reference.Memory → Lantern.Reference.ComputeStartSlotAtEpoch.Args → Nat :=
  Lantern.Proofs.ARM64.lantern_compute_start_slot_at_epoch.stepBound

theorem equal : Lantern.Reference.ComputeStartSlotAtEpoch.spec.Equal .arm64 stepBound machine :=
  Lantern.Proofs.ARM64.lantern_compute_start_slot_at_epoch.equal

theorem publicTrace : Lantern.Reference.ComputeStartSlotAtEpoch.spec.PublicTrace machine :=
  Lantern.Proofs.ARM64.lantern_compute_start_slot_at_epoch.publicTrace

theorem nonVacuity :
    ∃ e m a, Lantern.Reference.ComputeStartSlotAtEpoch.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.ARM64.lantern_compute_start_slot_at_epoch.nonVacuity

end Lantern.ARM64.lantern_compute_start_slot_at_epoch
