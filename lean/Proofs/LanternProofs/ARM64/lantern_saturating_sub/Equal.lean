import LanternReference.SaturatingSub
import LanternModels.ARM64.lantern_saturating_subImage
import LanternProofs.ARM64.Contract

/-!
ARM64 (`Armv8.0-A`, AAPCS64 2026Q3) `equal`, `publicTrace`, and `nonVacuity`
proofs for `lantern_saturating_sub` (`ARCHITECTURE.md` section 8).
-/
namespace Lantern.ARM64.lantern_saturating_sub

open Arm64
open Lantern.Reference
open Lantern.Reference.SaturatingSub
open Lantern.Models.ARM64
open Lantern.Models.ARM64.lantern_saturating_sub
open Lantern.Proofs.ARM64.Contract

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 7

def Hookless (prog : Arm64.Program) : Prop :=
  ∀ off, prog.hookAtOff? off = none

def mkEventFn (i : Arm64.Instr) (s : Arm64.State) : Event :=
  let target : Option (BitVec 64) :=
    match i with
    | .bl off => some (s.pc + off)
    | .blr r => some (s.readReg64 r)
    | _ => none
  ⟨s.pc, s.sp, dataAccesses i s, target⟩

def fixEnv (e : Env) : Prop :=
  e.prog.base = e.base ∧
  e.prog.code = words0.toList.flatMap Arm64.Program.wordToBytesLE ∧
  e.textBytes = e.prog.code.length ∧
  e.entryOffset = 0 ∧
  Hookless e.prog ∧
  e.mkEvent = mkEventFn

def machine : Lantern.Contract.Machine Args :=
  Lantern.Proofs.ARM64.Contract.machine spec argsList fixEnv

private def i0 : Arm64.Instr :=
  .ldr .W64 .X64 false (.gpr 3#5) (.Offset (.gpr 0#5) 0#64)
private def i1 : Arm64.Instr :=
  .ldr .W64 .X64 false (.gpr 4#5) (.Offset (.gpr 1#5) 0#64)
private def i2 : Arm64.Instr :=
  .addSubShift .W64 .SUBS (.gpr 5#5) (.gpr 3#5) (.gpr 4#5) .LSL 0
private def i3 : Arm64.Instr :=
  .condSelect .W64 .CSEL (.gpr 5#5) (.gpr 5#5) .xzr .HI
private def i4 : Arm64.Instr :=
  .str .X64 (.gpr 5#5) (.Offset (.gpr 2#5) 0#64)
private def i5 : Arm64.Instr :=
  .moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0
private def i6 : Arm64.Instr :=
  .ret (.gpr 30#5)

private theorem decode_i0 : Arm64.decode (words0[0]!) = some i0 := by decide
private theorem decode_i1 : Arm64.decode (words0[1]!) = some i1 := by decide
private theorem decode_i2 : Arm64.decode (words0[2]!) = some i2 := by decide
private theorem decode_i3 : Arm64.decode (words0[3]!) = some i3 := by decide
private theorem decode_i4 : Arm64.decode (words0[4]!) = some i4 := by decide
private theorem decode_i5 : Arm64.decode (words0[5]!) = some i5 := by decide
private theorem decode_i6 : Arm64.decode (words0[6]!) = some i6 := by decide

private theorem within_of_eq_add {a n i : Nat} (hfit : Fits a n) (hi : i < n) :
    Within a n (addr a + BitVec.ofNat 64 i) := by
  unfold Fits at hfit
  unfold Within addr
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : a < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : a + i < 2 ^ 64)]
  omega

private theorem mem_read8_write8 (m : Arm64.Memory) (a p : BitVec 64) (v : BitVec 8) :
    (m.write8 a v).read8 p = if p = a then v else m.read8 p := by
  by_cases h : p = a <;> simp [Arm64.Memory.read8, Arm64.Memory.write8, h]

private theorem mem_perm_write8 (m : Arm64.Memory) (a p : BitVec 64) (v : BitVec 8) :
    (m.write8 a v).perm p = m.perm p := by
  unfold Arm64.Memory.perm Arm64.Memory.write8 Arm64.Memory.rawPerm
  dsimp
  by_cases h : p = a
  · subst h; simp only [ite_true]
    cases hc : m.cells p with
    | none => simp
    | some pair =>
      rcases pair with ⟨opt, b⟩
      cases opt <;> rfl
  · simp [h]

private theorem mem_isLazyFree_write8_ne (m : Arm64.Memory) (a p : BitVec 64) (v : BitVec 8)
    (hne : p ≠ a) : (m.write8 a v).isLazyFree p = m.isLazyFree p := by
  unfold Arm64.Memory.isLazyFree Arm64.Memory.write8
  simp [hne]

private theorem mem_read8_write64_outside (m : Arm64.Memory) (a p : BitVec 64) (v : BitVec 64)
    (h : ∀ j : Nat, j < 8 → p ≠ a + BitVec.ofNat 64 j) :
    (m.write64 a v).read8 p = m.read8 p := by
  unfold Arm64.Memory.write64
  have h0 : p ≠ a + 0#64 := h 0 (by omega)
  have h1 := h 1 (by omega); have h2 := h 2 (by omega); have h3 := h 3 (by omega)
  have h4 := h 4 (by omega); have h5 := h 5 (by omega); have h6 := h 6 (by omega); have h7 := h 7 (by omega)
  simp only [mem_read8_write8, h7, h6, h5, h4, h3, h2, h1, h0, ↓reduceIte]

private theorem mem_perm_write64 (m : Arm64.Memory) (a p : BitVec 64) (v : BitVec 64) :
    (m.write64 a v).perm p = m.perm p := by
  unfold Arm64.Memory.write64
  simp only [mem_perm_write8]

private theorem mem_isLazyFree_write64_outside (m : Arm64.Memory) (a p : BitVec 64) (v : BitVec 64)
    (h : ∀ j : Nat, j < 8 → p ≠ a + BitVec.ofNat 64 j) :
    (m.write64 a v).isLazyFree p = m.isLazyFree p := by
  unfold Arm64.Memory.write64
  rw [mem_isLazyFree_write8_ne _ _ _ _ (h 7 (by omega))]
  rw [mem_isLazyFree_write8_ne _ _ _ _ (h 6 (by omega))]
  rw [mem_isLazyFree_write8_ne _ _ _ _ (h 5 (by omega))]
  rw [mem_isLazyFree_write8_ne _ _ _ _ (h 4 (by omega))]
  rw [mem_isLazyFree_write8_ne _ _ _ _ (h 3 (by omega))]
  rw [mem_isLazyFree_write8_ne _ _ _ _ (h 2 (by omega))]
  rw [mem_isLazyFree_write8_ne _ _ _ _ (h 1 (by omega))]
  rw [mem_isLazyFree_write8_ne _ _ _ _ (h 0 (by omega))]

private theorem addr_add_ne (a : BitVec 64) {i j : Nat} (hi : i < 2 ^ 64) (hj : j < 2 ^ 64) (hne : i ≠ j) :
    a + BitVec.ofNat 64 i ≠ a + BitVec.ofNat 64 j := by
  intro h
  have h1 : BitVec.ofNat 64 i = BitVec.ofNat 64 j := by
    have := congrArg (· - a) h
    simpa [BitVec.add_comm, BitVec.add_sub_cancel] using this
  have h2 := congrArg BitVec.toNat h1
  simp [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h2
  exact hne h2

private theorem write64_read8_offset (m : Arm64.Memory) (a v : BitVec 64) (i : Nat) (hi : i < 8) :
    (m.write64 a v).read8 (a + BitVec.ofNat 64 i) = v.extractLsb' (8 * i) 8 := by
  have hne : ∀ k : Nat, k < 8 → k ≠ i → a + BitVec.ofNat 64 i ≠ a + BitVec.ofNat 64 k :=
    fun k hk hki => addr_add_ne a (by omega) (by omega) (Ne.symm hki)
  have ite_ne : ∀ {α : Type} (p q : BitVec 64) (x y : α), p ≠ q → (if p = q then x else y) = y :=
    fun _ _ _ _ h => by simp [h]
  unfold Arm64.Memory.write64
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h0' : ∀ k, k < 8 → k ≠ 0 → a ≠ a + BitVec.ofNat 64 k :=
      fun k hk hki => by simpa [BitVec.add_zero] using hne k hk hki
    simp only [BitVec.add_zero, mem_read8_write8]
    rw [ite_ne _ _ _ _ (h0' 7 (by omega) (by omega)), ite_ne _ _ _ _ (h0' 6 (by omega) (by omega)),
        ite_ne _ _ _ _ (h0' 5 (by omega) (by omega)), ite_ne _ _ _ _ (h0' 4 (by omega) (by omega)),
        ite_ne _ _ _ _ (h0' 3 (by omega) (by omega)), ite_ne _ _ _ _ (h0' 2 (by omega) (by omega)),
        ite_ne _ _ _ _ (h0' 1 (by omega) (by omega))]
    simp
  · simp only [mem_read8_write8]
    rw [ite_ne _ _ _ _ (hne 7 (by omega) (by omega)), ite_ne _ _ _ _ (hne 6 (by omega) (by omega)),
        ite_ne _ _ _ _ (hne 5 (by omega) (by omega)), ite_ne _ _ _ _ (hne 4 (by omega) (by omega)),
        ite_ne _ _ _ _ (hne 3 (by omega) (by omega)), ite_ne _ _ _ _ (hne 2 (by omega) (by omega))]
    simp
  · simp only [mem_read8_write8]
    rw [ite_ne _ _ _ _ (hne 7 (by omega) (by omega)), ite_ne _ _ _ _ (hne 6 (by omega) (by omega)),
        ite_ne _ _ _ _ (hne 5 (by omega) (by omega)), ite_ne _ _ _ _ (hne 4 (by omega) (by omega)),
        ite_ne _ _ _ _ (hne 3 (by omega) (by omega))]
    simp
  · simp only [mem_read8_write8]
    rw [ite_ne _ _ _ _ (hne 7 (by omega) (by omega)), ite_ne _ _ _ _ (hne 6 (by omega) (by omega)),
        ite_ne _ _ _ _ (hne 5 (by omega) (by omega)), ite_ne _ _ _ _ (hne 4 (by omega) (by omega))]
    simp
  · simp only [mem_read8_write8]
    rw [ite_ne _ _ _ _ (hne 7 (by omega) (by omega)), ite_ne _ _ _ _ (hne 6 (by omega) (by omega)),
        ite_ne _ _ _ _ (hne 5 (by omega) (by omega))]
    simp
  · simp only [mem_read8_write8]
    rw [ite_ne _ _ _ _ (hne 7 (by omega) (by omega)), ite_ne _ _ _ _ (hne 6 (by omega) (by omega))]
    simp
  · simp only [mem_read8_write8]
    rw [ite_ne _ _ _ _ (hne 7 (by omega) (by omega))]
    simp
  · simp [mem_read8_write8]

private theorem toNat_append {n m : Nat} (hi : BitVec n) (lo : BitVec m) :
    (hi ++ lo).toNat = hi.toNat * 2 ^ m + lo.toNat := by
  let hi' : BitVec (n + m) := hi.setWidth (n + m)
  let lo' : BitVec (n + m) := lo.setWidth (n + m)
  have hor : hi ++ lo = (hi' <<< m) ||| lo' := by
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    rw [BitVec.getLsbD_append, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    by_cases hkm : k < m
    · simp [hkm, lo', hk]
    · have hlo : lo'.getLsbD k = false := by
        simp only [lo', BitVec.getLsbD_setWidth, hk]
        change lo.toNat.testBit k = false
        exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le lo.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
      have hlo_b : lo'[k] = false := by simpa [lo', hk] using hlo
      simp [hkm, hi', show k - m < n + m by omega, hk, hlo_b]
  have hdisj : (hi' <<< m) &&& lo' = 0 := by
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    rw [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft]
    have hz : (0 : BitVec (n + m)).getLsbD k = false := BitVec.getLsbD_zero
    rw [hz]
    by_cases hkm : k < m
    · simp [hkm]
    · have hlo : lo'.getLsbD k = false := by
        simp only [lo', BitVec.getLsbD_setWidth, hk]
        change lo.toNat.testBit k = false
        exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le lo.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [hlo]
  have hadd := BitVec.add_eq_or_of_and_eq_zero (x := hi' <<< m) (y := lo') hdisj
  have hhi_val : hi'.toNat = hi.toNat := by
    dsimp [hi']; rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hi.isLt (Nat.pow_le_pow_right (by decide) (by omega)))]
  have hlo_val : lo'.toNat = lo.toNat := by
    dsimp [lo']; rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le lo.isLt (Nat.pow_le_pow_right (by decide) (by omega)))]
  rw [hor, ← hadd, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hhi_val, hlo_val]
  have hmul_lt : hi.toNat * 2 ^ m < 2 ^ (n + m) := by
    rw [Nat.pow_add]; exact Nat.mul_lt_mul_of_pos_right hi.isLt (Nat.two_pow_pos m)
  have hsum_lt : hi.toNat * 2 ^ m + lo.toNat < 2 ^ (n + m) := by
    have hhi_le : hi.toNat + 1 ≤ 2 ^ n := hi.isLt
    have h1 : (hi.toNat + 1) * 2 ^ m ≤ 2 ^ n * 2 ^ m := Nat.mul_le_mul_right (2 ^ m) hhi_le
    rw [Nat.add_mul, Nat.one_mul, ← Nat.pow_add] at h1
    have hlo_lt := lo.isLt
    omega
  rw [Nat.mod_eq_of_lt hmul_lt, Nat.mod_eq_of_lt hsum_lt]

private theorem read64_toNat_eq_u64At (m : Arm64.Memory) (r : Lantern.Reference.Memory) (a : Nat)
    (hm : ∀ p, m.read8 p = r p) (hfit : Fits a 8) :
    (m.read64 (addr a)).toNat = u64At r a := by
  unfold Fits at hfit
  have hb : ∀ i, i < 8 → (m.read8 (addr a + BitVec.ofNat 64 i)).toNat = (byteAt r (a + i)).toNat := by
    intro i hi
    have hadd : addr a + BitVec.ofNat 64 i = addr (a + i) := by
      apply BitVec.eq_of_toNat_eq
      simp [addr, BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : a < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : a + i < 2 ^ 64)]
    rw [hadd, byteAt, ← hm]
    rfl
  have h0 := hb 0 (by omega); simp only [Nat.add_zero] at h0
  have h1 := hb 1 (by omega)
  have h2 := hb 2 (by omega)
  have h3 := hb 3 (by omega)
  have h4 := hb 4 (by omega)
  have h5 := hb 5 (by omega)
  have h6 := hb 6 (by omega)
  have h7 := hb 7 (by omega)
  unfold Arm64.Memory.read64 u64At
  simp only [toNat_append, readLE]
  rw [← h0, ← h1, ← h2, ← h3, ← h4, ← h5, ← h6, ← h7]
  rw [show (2 ^ 8 : Nat) = 256 from rfl]
  omega

private theorem u64At_write64 (m : Arm64.Memory) (a : Nat) (v : BitVec 64) (hfit : Fits a 8) :
    u64At (fun p => (m.write64 (addr a) v).read8 p) a = v.toNat := by
  unfold Fits at hfit
  have hb : ∀ i, i < 8 → (byteAt (fun p => (m.write64 (addr a) v).read8 p) (a + i)).toNat = (v.toNat / 256 ^ i) % 256 := by
    intro i hi
    unfold byteAt
    have hadd : addr (a + i) = addr a + BitVec.ofNat 64 i := by
      apply BitVec.eq_of_toNat_eq
      simp [addr, BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : a < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : a + i < 2 ^ 64)]
    rw [hadd]
    change ((m.write64 (addr a) v).read8 (addr a + BitVec.ofNat 64 i)).toNat = _
    rw [write64_read8_offset m (addr a) v i hi]
    simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow, Nat.pow_mul]
  have h0 := hb 0 (by omega); simp only [Nat.add_zero] at h0
  have h1 := hb 1 (by omega)
  have h2 := hb 2 (by omega)
  have h3 := hb 3 (by omega)
  have h4 := hb 4 (by omega)
  have h5 := hb 5 (by omega)
  have h6 := hb 6 (by omega)
  have h7 := hb 7 (by omega)
  have hv := v.isLt
  unfold u64At
  simp only [readLE, h0, h1, h2, h3, h4, h5, h6, h7]
  let q := fun k => v.toNat / 256 ^ k
  have hstep : ∀ k, q k % 256 + 256 * q (k + 1) = q k := fun k => by
    dsimp [q]
    rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]
    exact Nat.mod_add_div _ 256
  have h8 : q 8 = 0 := by
    dsimp [q]
    exact Nat.div_eq_of_lt hv
  have hd7 : q 7 % 256 + 256 * 0 = q 7 := by
    simpa [h8] using hstep 7
  have hd6 := hstep 6
  have hd5 := hstep 5
  have hd4 := hstep 4
  have hd3 := hstep 3
  have hd2 := hstep 2
  have hd1 := hstep 1
  have hd0 := hstep 0
  have hq0 : q 0 = v.toNat := by dsimp [q]; simp
  change q 0 % 256 + 256 * (q 1 % 256 + 256 * (q 2 % 256 + 256 * (q 3 % 256 +
    256 * (q 4 % 256 + 256 * (q 5 % 256 + 256 * (q 6 % 256 + 256 * (q 7 % 256 + 256 * 0))))))) = v.toNat
  rw [hd7, hd6, hd5, hd4, hd3, hd2, hd1, hd0, hq0]

private theorem codeLoaded_write64 (prog : Arm64.Program) (m : Arm64.Memory) (a : Nat) (v : BitVec 64)
    (hl : prog.CodeLoaded m) (hapart : ∀ q, Within a 8 q → ¬Within prog.base.toNat prog.code.length q)
    (hfit : Fits a 8) :
    prog.CodeLoaded (m.write64 (addr a) v) := by
  unfold Program.CodeLoaded at hl ⊢
  rcases hl with ⟨halign, hplaced, hbytes⟩
  refine ⟨halign, hplaced, fun i hi => ?_⟩
  have hq : ∀ j, j < 8 → prog.base + BitVec.ofNat 64 i ≠ addr a + BitVec.ofNat 64 j := by
    intro j hj heq
    have hw : Within a 8 (prog.base + BitVec.ofNat 64 i) := by
      rw [heq]; exact within_of_eq_add hfit hj
    apply hapart _ hw
    unfold Within
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  rcases hbytes i hi with ⟨hr, hp, hf⟩
  exact ⟨by rw [mem_read8_write64_outside _ _ _ _ hq]; exact hr,
         by rw [mem_perm_write64]; exact hp,
         by rw [mem_isLazyFree_write64_outside _ _ _ _ hq]; exact hf⟩

private theorem canRead_8_of_1 (m : Arm64.Memory) (a : BitVec 64)
    (h : ∀ j : Nat, j < 8 → m.canRead (a + BitVec.ofNat 64 j) 1 = true) :
    m.canRead a 8 = true := by
  have hadd : ∀ k : Nat, a + BitVec.ofNat 64 k + 1#64 = a + BitVec.ofNat 64 (k + 1) := by
    intro k; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
  have hb : ∀ j : Nat, j < 8 →
      ((m.perm (a + BitVec.ofNat 64 j)).r = true) ∧
      ((!m.isLazyFree (a + BitVec.ofNat 64 j)) = true) := by
    intro j hj
    have hj1 := h j hj
    simp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree, Bool.and_true,
      Bool.and_eq_true] at hj1
    exact hj1
  have r0 := hb 0 (by omega); simp only [BitVec.add_zero] at r0
  have r1 := hb 1 (by omega)
  have r2 := hb 2 (by omega)
  have r3 := hb 3 (by omega)
  have r4 := hb 4 (by omega)
  have r5 := hb 5 (by omega)
  have r6 := hb 6 (by omega)
  have r7 := hb 7 (by omega)
  simp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree, hadd,
    r0.1, r0.2, r1.1, r1.2, r2.1, r2.2, r3.1, r3.2, r4.1, r4.2, r5.1, r5.2, r6.1, r6.2, r7.1, r7.2]
  rfl

private theorem canWrite_8_of_1 (m : Arm64.Memory) (a : BitVec 64)
    (h : ∀ j : Nat, j < 8 → m.canWrite (a + BitVec.ofNat 64 j) 1 = true) :
    m.canWrite a 8 = true := by
  have hadd : ∀ k : Nat, a + BitVec.ofNat 64 k + 1#64 = a + BitVec.ofNat 64 (k + 1) := by
    intro k; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
  have hb : ∀ j : Nat, j < 8 →
      ((m.perm (a + BitVec.ofNat 64 j)).w && !(m.perm (a + BitVec.ofNat 64 j)).x) = true := by
    intro j hj
    have hj1 := h j hj
    simp only [Arm64.Memory.canWrite, Arm64.Memory.allPerm, Bool.and_true] at hj1
    exact hj1
  have r0 := hb 0 (by omega); simp only [BitVec.add_zero] at r0
  have r1 := hb 1 (by omega)
  have r2 := hb 2 (by omega)
  have r3 := hb 3 (by omega)
  have r4 := hb 4 (by omega)
  have r5 := hb 5 (by omega)
  have r6 := hb 6 (by omega)
  have r7 := hb 7 (by omega)
  simp only [Arm64.Memory.canWrite, Arm64.Memory.allPerm, hadd, r0, r1, r2, r3, r4, r5, r6, r7]
  rfl

private theorem word_at (k : Nat) (hk : k < 7) :
    let bytes := words0.toList.flatMap Arm64.Program.wordToBytesLE
    have hb : ∀ j < 4, 4 * k + j < bytes.length := fun j hj => by
      have hlen : bytes.length = 28 := by decide
      omega
    bytes[4 * k + 3]'(hb 3 (by omega)) ++
      bytes[4 * k + 2]'(hb 2 (by omega)) ++
      bytes[4 * k + 1]'(hb 1 (by omega)) ++
      bytes[4 * k + 0]'(hb 0 (by omega)) = words0[k]! := by
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +revert

private theorem fetchMem_word (prog : Arm64.Program) (m : Arm64.Memory) (k : Nat) (hk : k < 7)
    (hcode : prog.code = words0.toList.flatMap Arm64.Program.wordToBytesLE)
    (hhook : Hookless prog) (hl : prog.CodeLoaded m) :
    prog.fetchMem m (prog.base + BitVec.ofNat 64 (4 * k)) = Arm64.decode (words0[k]!) := by
  unfold Program.CodeLoaded at hl
  rcases hl with ⟨halign, hplaced, hbytes⟩
  have hlen : prog.code.length = 28 := by rw [hcode]; decide
  have hpc_nat : (prog.base + BitVec.ofNat 64 (4 * k)).toNat = prog.base.toNat + 4 * k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hpc_mod : (prog.base + BitVec.ofNat 64 (4 * k)).toNat % 4 = 0 := by
    rw [hpc_nat]; omega
  have h_add : ∀ j : Nat, prog.base + BitVec.ofNat 64 (4 * k) + BitVec.ofNat 64 j = prog.base + BitVec.ofNat 64 (4 * k + j) := by
    intro j
    rw [BitVec.add_assoc]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, Nat.add_mod]
  have h_perm : ∀ j : Nat, j < 4 → m.perm (prog.base + BitVec.ofNat 64 (4 * k + j)) = some Perm.rx := by
    intro j hj; exact (hbytes (4 * k + j) (by rw [hlen]; omega)).2.1
  have hcanExec : m.canExec (prog.base + BitVec.ofNat 64 (4 * k)) 4 = true := by
    unfold Arm64.Memory.canExec
    simp only [Arm64.Memory.allPerm]
    have h0 : m.perm (prog.base + BitVec.ofNat 64 (4 * k)) = some Perm.rx := h_perm 0 (by omega)
    have h1 := h_perm 1 (by omega); have h2 := h_perm 2 (by omega); have h3 := h_perm 3 (by omega)
    have ha1 : prog.base + BitVec.ofNat 64 (4 * k) + 1#64 = prog.base + BitVec.ofNat 64 (4 * k + 1) := h_add 1
    have ha2 : prog.base + BitVec.ofNat 64 (4 * k + 1) + 1#64 = prog.base + BitVec.ofNat 64 (4 * k + 2) := by
      rw [← h_add 1, ← h_add 2, BitVec.add_assoc]; rfl
    have ha3 : prog.base + BitVec.ofNat 64 (4 * k + 2) + 1#64 = prog.base + BitVec.ofNat 64 (4 * k + 3) := by
      rw [← h_add 2, ← h_add 3, BitVec.add_assoc]; rfl
    rw [h0, ha1, h1, ha2, h2, ha3, h3]
    decide
  have h_r8 : ∀ (j : Nat) (hj : j < 4), m.read8 (prog.base + BitVec.ofNat 64 (4 * k + j)) = prog.code[4 * k + j]'(by rw [hlen]; omega) := by
    intro j hj; exact (hbytes (4 * k + j) (by rw [hlen]; omega)).1
  have hread32 : m.read32 (prog.base + BitVec.ofNat 64 (4 * k)) = words0[k]! := by
    unfold Arm64.Memory.read32
    simp only [h_add]
    rw [h_r8 0 (by omega), h_r8 1 (by omega), h_r8 2 (by omega), h_r8 3 (by omega)]
    simp only [hcode]
    exact word_at k hk
  unfold Hookless at hhook
  unfold Arm64.Program.fetchMem Arm64.Program.externAt?
  rw [hhook _]
  simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
    hpc_mod, ne_eq, not_true_eq_false, hcanExec, Bool.not_true, hread32]

private theorem subs_csel_hi (a b : BitVec 64) :
    (if ConditionHolds .HI (AddWithCarry64 a (~~~b) true).2 then a - b else 0#64) =
      BitVec.ofNat 64 (a.toNat - b.toNat) := by
  let sum : BitVec 65 := 1#65 + ((~~~b).setWidth 65 + a.setWidth 65)
  have hnot : (~~~b).toNat = 2 ^ 64 - 1 - b.toNat := BitVec.toNat_not
  have ha := a.isLt
  have hb := b.isLt
  have husum : sum.toNat = 2 ^ 64 + a.toNat - b.toNat := by
    dsimp [sum]
    simp only [BitVec.toNat_setWidth]
    simp [hnot]
    omega
  have htrunc : sum.setWidth 64 = a - b := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, husum, BitVec.toNat_sub]
    omega
  have hmsb : sum.msb = decide (b.toNat ≤ a.toNat) := by
    rw [BitVec.msb_eq_decide, husum]
    by_cases hle : b.toNat ≤ a.toNat <;> simp [hle] <;> omega
  change (if (sum.msb && !(sum.setWidth 64 == 0#64)) then a - b else 0#64) = BitVec.ofNat 64 (a.toNat - b.toNat)
  rw [htrunc, hmsb]
  by_cases hlt : b.toNat < a.toNat
  · have hle : b.toNat ≤ a.toNat := by omega
    have hne : a - b ≠ 0#64 := by
      intro heq
      have ht := congrArg BitVec.toNat heq
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hle), BitVec.toNat_ofNat] at ht
      omega
    simp [hle, hne]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hle), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  · by_cases heq : a = b
    · subst heq; simp [BitVec.sub_self, Nat.sub_self]
    · have hnle : ¬(b.toNat ≤ a.toNat) := fun hle => heq (BitVec.eq_of_toNat_eq (by omega))
      have hzero : a.toNat - b.toNat = 0 := by omega
      simp [hnle, hzero]

private theorem readReg64_writeReg64_same (s : Arm64.State) (idx : BitVec 5) (hne : idx ≠ 31#5) (v : BitVec 64) :
    (s.writeReg64 (.gpr idx) v).readReg64 (.gpr idx) = v := by
  simp [Arm64.State.readReg64, Arm64.State.writeReg64, RegFile.read, RegFile.write, hne]

private theorem readReg64_writeReg64_ne (s : Arm64.State) (r1 r2 : Arm64.Reg) (hne : r1 ≠ r2) (v : BitVec 64)
    (h1 : r1 ≠ .gpr 31#5) :
    (s.writeReg64 r1 v).readReg64 r2 = s.readReg64 r2 := by
  cases r1 with
  | gpr i1 =>
    cases r2 with
    | gpr i2 =>
      have hi : i2 ≠ i1 := fun h => hne (by rw [h])
      have hi1 : (i1 == 31#5) = false := beq_false_of_ne (fun h => h1 (by rw [h]))
      simp [Arm64.State.readReg64, Arm64.State.writeReg64, RegFile.read, RegFile.write, hi, hi1]
    | sp => simp [Arm64.State.readReg64, Arm64.State.writeReg64]
    | xzr => simp [Arm64.State.readReg64]
  | sp =>
    cases r2 with
    | gpr i2 => simp [Arm64.State.readReg64, Arm64.State.writeReg64]
    | sp => exact absurd rfl hne
    | xzr => simp [Arm64.State.readReg64]
  | xzr =>
    cases r2 <;> simp [Arm64.State.readReg64, Arm64.State.writeReg64]

private theorem gpr_ne_argReg_cs {i : Nat} (hi : i ≤ 5) {k : Nat} (hk : (19 ≤ k ∧ k ≤ 29) ∨ k = 18) :
    Arm64.Reg.gpr (BitVec.ofNat 5 i) ≠ argReg k := by
  intro heq
  have h1 : BitVec.ofNat 5 i = BitVec.ofNat 5 k := by injection heq
  have h2 := congrArg BitVec.toNat h1
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 32),
    Nat.mod_eq_of_lt (by omega : k < 32)] at h2
  omega

private theorem add_four_mul (base : BitVec 64) (k : Nat) :
    base + BitVec.ofNat 64 (4 * k) + 4#64 = base + BitVec.ofNat 64 (4 * (k + 1)) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add]
  omega

private theorem step_ldr0 (prog : Arm64.Program) (s : Arm64.State) (dst src : BitVec 5)
    (hcan : s.mem.canRead (s.readReg64 (.gpr src)) 8 = true) :
    prog.evalInst (.ldr .W64 .X64 false (.gpr dst) (.Offset (.gpr src) 0#64)) s =
      { s.writeReg64 (.gpr dst) (s.mem.read64 (s.readReg64 (.gpr src))) with pc := s.pc + 4#64 } := by
  dsimp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execLdr]
  have hsp : checkAddrSPAligned s (.Offset (.gpr src) 0#64) = true := rfl
  have hea : evalAddrMode s (.Offset (.gpr src) 0#64) = (s.readReg64 (.gpr src), none) := by
    simp [evalAddrMode]
  rw [hsp]
  simp only [Bool.not_true]
  rw [hea]
  dsimp only
  rw [show Arm64.MemWidth.X64.bytes = 8 from rfl, hcan]
  rfl

private theorem step_subs (prog : Arm64.Program) (s : Arm64.State) (rd rn rm : BitVec 5) :
    prog.evalInst (.addSubShift .W64 .SUBS (.gpr rd) (.gpr rn) (.gpr rm) .LSL 0) s =
      { (s.writeReg64 (.gpr rd) (AddWithCarry64 (s.readReg64 (.gpr rn)) (~~~(s.readReg64 (.gpr rm))) true).1) with
        pstate := (AddWithCarry64 (s.readReg64 (.gpr rn)) (~~~(s.readReg64 (.gpr rm))) true).2,
        pc := s.pc + 4#64 } := by
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execAddSubShift, shiftVal, shift64,
    evalAddSub, Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.setPState,
    Arm64.State.advancePC, ↓reduceIte, Nat.zero_mod, BitVec.shiftLeft_zero]
  rfl

private theorem step_csel_hi_xzr (prog : Arm64.Program) (s : Arm64.State) (rd rn : BitVec 5) :
    prog.evalInst (.condSelect .W64 .CSEL (.gpr rd) (.gpr rn) .xzr .HI) s =
      { s.writeReg64 (.gpr rd) (if ConditionHolds .HI s.pstate then s.readReg64 (.gpr rn) else 0#64) with
        pc := s.pc + 4#64 } := by
  unfold Arm64.Program.evalInst Arm64.execInstWithSvc execCondSelect
  simp only [Arm64.State.readReg, Arm64.State.readReg64, Arm64.State.writeReg, Arm64.State.advancePC]
  rfl

private theorem step_str0 (prog : Arm64.Program) (s : Arm64.State) (src dst : BitVec 5)
    (hcan : s.mem.canWrite (s.readReg64 (.gpr dst)) 8 = true) :
    prog.evalInst (.str .X64 (.gpr src) (.Offset (.gpr dst) 0#64)) s =
      { s with mem := s.mem.write64 (s.readReg64 (.gpr dst)) (s.readReg64 (.gpr src)), pc := s.pc + 4#64 } := by
  dsimp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execStr]
  have hsp : checkAddrSPAligned s (.Offset (.gpr dst) 0#64) = true := rfl
  have hea : evalAddrMode s (.Offset (.gpr dst) 0#64) = (s.readReg64 (.gpr dst), none) := by
    simp [evalAddrMode]
  rw [hsp]
  simp only [Bool.not_true]
  rw [hea]
  dsimp only
  rw [show Arm64.MemWidth.X64.bytes = 8 from rfl, hcan]
  rfl

private theorem step_movz0 (prog : Arm64.Program) (s : Arm64.State) (rd : BitVec 5) :
    prog.evalInst (.moveWide .W64 .MOVZ (.gpr rd) 0#16 0) s =
      { s.writeReg64 (.gpr rd) 0#64 with pc := s.pc + 4#64 } := by
  rfl

private theorem step_ret (prog : Arm64.Program) (s : Arm64.State) (rn : Arm64.Reg) :
    prog.evalInst (.ret rn) s = { s with pc := s.readReg64 rn } := by
  rfl

private theorem run_and_unique (e : Env) (m : Lantern.Reference.Memory) (x : Args)
    (ent : spec.entry m x) (adm : machine.admissible e m x) :
    ∃ f evs, DWalk e.prog e.mkEvent 0 e.state f evs ∧
      evs = [e.mkEvent i0 e.state,
             e.mkEvent i1 (e.prog.evalInst i0 e.state),
             e.mkEvent i2 (e.prog.evalInst i1 (e.prog.evalInst i0 e.state)),
             e.mkEvent i3 (e.prog.evalInst i2 (e.prog.evalInst i1 (e.prog.evalInst i0 e.state))),
             e.mkEvent i4 (e.prog.evalInst i3 (e.prog.evalInst i2 (e.prog.evalInst i1 (e.prog.evalInst i0 e.state)))),
             e.mkEvent i5 (e.prog.evalInst i4 (e.prog.evalInst i3 (e.prog.evalInst i2 (e.prog.evalInst i1 (e.prog.evalInst i0 e.state))))),
             e.mkEvent i6 (e.prog.evalInst i5 (e.prog.evalInst i4 (e.prog.evalInst i3 (e.prog.evalInst i2 (e.prog.evalInst i1 (e.prog.evalInst i0 e.state))))))] ∧
      f.status = .Running ∧
      (f.readReg64 (argReg 0)).toNat = Status.OK ∧
      f.pc = ret e ∧
      f.sp = e.state.sp ∧
      (∀ k, 19 ≤ k → k ≤ 29 → f.readReg64 (argReg k) = e.state.readReg64 (argReg k)) ∧
      f.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) ∧
      f.mem = e.state.mem.write64 (addr x.out) (BitVec.ofNat 64 (u64At m x.a - u64At m x.b)) := by
  rcases ent with ⟨_, _, _, ha_fit, hb_fit, ho_fit⟩
  rcases adm with ⟨⟨hpbase, hcode, htext, heoff, hhook, hmk⟩, hadm⟩
  have hl0 : e.prog.CodeLoaded e.state.mem := hadm.loaded
  have hrun0 : e.state.status = .Running := hadm.running
  have hx0 : e.state.readReg64 (.gpr 0#5) = addr x.a := hadm.argRegs 0 (by simp [argsList])
  have hx1 : e.state.readReg64 (.gpr 1#5) = addr x.b := hadm.argRegs 1 (by simp [argsList])
  have hx2 : e.state.readReg64 (.gpr 2#5) = addr x.out := hadm.argRegs 2 (by simp [argsList])
  have hpc0 : e.state.pc = e.prog.base + BitVec.ofNat 64 (4 * 0) := by
    rw [hadm.pc, heoff, hpbase]
  have hcan_a : e.state.mem.canRead (addr x.a) 8 = true := by
    apply canRead_8_of_1
    intro j hj
    exact hadm.readPerm _ (Or.inl (within_of_eq_add ha_fit hj))
  have hcan_b : e.state.mem.canRead (addr x.b) 8 = true := by
    apply canRead_8_of_1
    intro j hj
    exact hadm.readPerm _ (Or.inr (within_of_eq_add hb_fit hj))
  have hcan_out : e.state.mem.canWrite (addr x.out) 8 = true := by
    apply canWrite_8_of_1
    intro j hj
    exact (hadm.writePerm _ (within_of_eq_add ho_fit hj)).2
  have hf0 : e.prog.fetchMem e.state.mem e.state.pc = some i0 := by
    rw [hpc0, fetchMem_word _ _ 0 (by omega) hcode hhook hl0, decode_i0]
  -- Step 0: ldr x3, [x0]
  let s1 := e.prog.evalInst i0 e.state
  have hs1 : s1 = { (e.state.writeReg64 (.gpr 3#5) (e.state.mem.read64 (addr x.a))) with
      pc := e.prog.base + BitVec.ofNat 64 (4 * 1) } := by
    dsimp [s1, i0]
    rw [step_ldr0 _ _ _ _ (by rw [hx0]; exact hcan_a), hx0, hpc0, add_four_mul]
  have hs1_run : s1.status = .Running := by rw [hs1]; exact hrun0
  have hs1_mem : s1.mem = e.state.mem := by rw [hs1]; rfl
  have hs1_pc : s1.pc = e.prog.base + BitVec.ofNat 64 (4 * 1) := by rw [hs1]
  have hs1_x3 : s1.readReg64 (.gpr 3#5) = e.state.mem.read64 (addr x.a) := by
    rw [hs1]; exact readReg64_writeReg64_same _ 3#5 (by decide) _
  have hs1_x1 : s1.readReg64 (.gpr 1#5) = addr x.b := by
    rw [hs1]; exact (readReg64_writeReg64_ne _ (.gpr 3#5) (.gpr 1#5) (by decide) _ (by decide)).trans hx1
  have hs1_x2 : s1.readReg64 (.gpr 2#5) = addr x.out := by
    rw [hs1]; exact (readReg64_writeReg64_ne _ (.gpr 3#5) (.gpr 2#5) (by decide) _ (by decide)).trans hx2
  have hs1_x30 : s1.readReg64 (argReg 30) = ret e := by
    rw [hs1]; exact readReg64_writeReg64_ne _ (.gpr 3#5) (argReg 30) (by decide) _ (by decide)
  have hs1_sp : s1.sp = e.state.sp := by rw [hs1]; rfl
  have hs1_cs : ∀ k, (19 ≤ k ∧ k ≤ 29) ∨ k = 18 → s1.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
    intro k hk
    rw [hs1]; exact readReg64_writeReg64_ne _ (.gpr 3#5) (argReg k) (gpr_ne_argReg_cs (by decide) hk) _ (by decide)
  have hf1 : e.prog.fetchMem s1.mem s1.pc = some i1 := by
    rw [hs1_mem, hs1_pc, fetchMem_word _ _ 1 (by omega) hcode hhook hl0, decode_i1]
  -- Step 1: ldr x4, [x1]
  let s2 := e.prog.evalInst i1 s1
  have hs2 : s2 = { (s1.writeReg64 (.gpr 4#5) (e.state.mem.read64 (addr x.b))) with
      pc := e.prog.base + BitVec.ofNat 64 (4 * 2) } := by
    dsimp [s2, i1]
    rw [step_ldr0 _ _ _ _ (by rw [hs1_x1, hs1_mem]; exact hcan_b), hs1_x1, hs1_mem, hs1_pc, add_four_mul]
  have hs2_run : s2.status = .Running := by rw [hs2]; exact hs1_run
  have hs2_mem : s2.mem = e.state.mem := by rw [hs2]; exact hs1_mem
  have hs2_pc : s2.pc = e.prog.base + BitVec.ofNat 64 (4 * 2) := by rw [hs2]
  have hs2_x3 : s2.readReg64 (.gpr 3#5) = e.state.mem.read64 (addr x.a) := by
    rw [hs2]; exact (readReg64_writeReg64_ne _ (.gpr 4#5) (.gpr 3#5) (by decide) _ (by decide)).trans hs1_x3
  have hs2_x4 : s2.readReg64 (.gpr 4#5) = e.state.mem.read64 (addr x.b) := by
    rw [hs2]; exact readReg64_writeReg64_same _ 4#5 (by decide) _
  have hs2_x2 : s2.readReg64 (.gpr 2#5) = addr x.out := by
    rw [hs2]; exact (readReg64_writeReg64_ne _ (.gpr 4#5) (.gpr 2#5) (by decide) _ (by decide)).trans hs1_x2
  have hs2_x30 : s2.readReg64 (argReg 30) = ret e := by
    rw [hs2]; exact (readReg64_writeReg64_ne _ (.gpr 4#5) (argReg 30) (by decide) _ (by decide)).trans hs1_x30
  have hs2_sp : s2.sp = e.state.sp := by rw [hs2]; exact hs1_sp
  have hs2_cs : ∀ k, (19 ≤ k ∧ k ≤ 29) ∨ k = 18 → s2.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
    intro k hk
    rw [hs2]; exact (readReg64_writeReg64_ne _ (.gpr 4#5) (argReg k) (gpr_ne_argReg_cs (by decide) hk) _ (by decide)).trans (hs1_cs k hk)
  have hf2 : e.prog.fetchMem s2.mem s2.pc = some i2 := by
    rw [hs2_mem, hs2_pc, fetchMem_word _ _ 2 (by omega) hcode hhook hl0, decode_i2]
  -- Step 2: subs x5, x3, x4
  let s3 := e.prog.evalInst i2 s2
  let va := e.state.mem.read64 (addr x.a)
  let vb := e.state.mem.read64 (addr x.b)
  have hs3 : s3 = { (s2.writeReg64 (.gpr 5#5) (AddWithCarry64 va (~~~vb) true).1) with
      pstate := (AddWithCarry64 va (~~~vb) true).2,
      pc := e.prog.base + BitVec.ofNat 64 (4 * 3) } := by
    dsimp [s3, i2, va, vb]
    rw [step_subs, hs2_x3, hs2_x4, hs2_pc, add_four_mul]
  have hs3_run : s3.status = .Running := by rw [hs3]; exact hs2_run
  have hs3_mem : s3.mem = e.state.mem := by rw [hs3]; exact hs2_mem
  have hs3_pc : s3.pc = e.prog.base + BitVec.ofNat 64 (4 * 3) := by rw [hs3]
  have hs3_x5 : s3.readReg64 (.gpr 5#5) = (AddWithCarry64 va (~~~vb) true).1 := by
    rw [hs3]; exact readReg64_writeReg64_same _ 5#5 (by decide) _
  have hs3_ps : s3.pstate = (AddWithCarry64 va (~~~vb) true).2 := by rw [hs3]
  have hs3_x2 : s3.readReg64 (.gpr 2#5) = addr x.out := by
    rw [hs3]; exact (readReg64_writeReg64_ne _ (.gpr 5#5) (.gpr 2#5) (by decide) _ (by decide)).trans hs2_x2
  have hs3_x30 : s3.readReg64 (argReg 30) = ret e := by
    rw [hs3]; exact (readReg64_writeReg64_ne _ (.gpr 5#5) (argReg 30) (by decide) _ (by decide)).trans hs2_x30
  have hs3_sp : s3.sp = e.state.sp := by rw [hs3]; exact hs2_sp
  have hs3_cs : ∀ k, (19 ≤ k ∧ k ≤ 29) ∨ k = 18 → s3.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
    intro k hk
    rw [hs3]; exact (readReg64_writeReg64_ne _ (.gpr 5#5) (argReg k) (gpr_ne_argReg_cs (by decide) hk) _ (by decide)).trans (hs2_cs k hk)
  have hsub_val : (AddWithCarry64 va (~~~vb) true).1 = va - vb := by
    unfold AddWithCarry64
    dsimp
    apply BitVec.eq_of_toNat_eq
    have hva_lt := va.isLt; have hvb_lt := vb.isLt
    have hnot : (~~~vb).toNat = 2 ^ 64 - 1 - vb.toNat := BitVec.toNat_not
    rw [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_sub]
    simp only [BitVec.toNat_setWidth, hnot, BitVec.toNat_ofNat]
    omega
  have hf3 : e.prog.fetchMem s3.mem s3.pc = some i3 := by
    rw [hs3_mem, hs3_pc, fetchMem_word _ _ 3 (by omega) hcode hhook hl0, decode_i3]
  -- Step 3: csel x5, x5, xzr, hi
  let s4 := e.prog.evalInst i3 s3
  have hs4_val : (if ConditionHolds .HI s3.pstate then s3.readReg64 (.gpr 5#5) else 0#64) =
      BitVec.ofNat 64 (u64At m x.a - u64At m x.b) := by
    rw [hs3_ps, hs3_x5, hsub_val, subs_csel_hi]
    have hva_nat : va.toNat = u64At m x.a := read64_toNat_eq_u64At e.state.mem m x.a hadm.memory ha_fit
    have hvb_nat : vb.toNat = u64At m x.b := read64_toNat_eq_u64At e.state.mem m x.b hadm.memory hb_fit
    rw [hva_nat, hvb_nat]
  have hs4 : s4 = { (s3.writeReg64 (.gpr 5#5) (BitVec.ofNat 64 (u64At m x.a - u64At m x.b))) with
      pc := e.prog.base + BitVec.ofNat 64 (4 * 4) } := by
    dsimp [s4, i3]
    rw [step_csel_hi_xzr, hs4_val, hs3_pc, add_four_mul]
  have hs4_run : s4.status = .Running := by rw [hs4]; exact hs3_run
  have hs4_mem : s4.mem = e.state.mem := by rw [hs4]; exact hs3_mem
  have hs4_pc : s4.pc = e.prog.base + BitVec.ofNat 64 (4 * 4) := by rw [hs4]
  have hs4_x5 : s4.readReg64 (.gpr 5#5) = BitVec.ofNat 64 (u64At m x.a - u64At m x.b) := by
    rw [hs4]; exact readReg64_writeReg64_same _ 5#5 (by decide) _
  have hs4_x2 : s4.readReg64 (.gpr 2#5) = addr x.out := by
    rw [hs4]; exact (readReg64_writeReg64_ne _ (.gpr 5#5) (.gpr 2#5) (by decide) _ (by decide)).trans hs3_x2
  have hs4_x30 : s4.readReg64 (argReg 30) = ret e := by
    rw [hs4]; exact (readReg64_writeReg64_ne _ (.gpr 5#5) (argReg 30) (by decide) _ (by decide)).trans hs3_x30
  have hs4_sp : s4.sp = e.state.sp := by rw [hs4]; exact hs3_sp
  have hs4_cs : ∀ k, (19 ≤ k ∧ k ≤ 29) ∨ k = 18 → s4.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
    intro k hk
    rw [hs4]; exact (readReg64_writeReg64_ne _ (.gpr 5#5) (argReg k) (gpr_ne_argReg_cs (by decide) hk) _ (by decide)).trans (hs3_cs k hk)
  have hf4 : e.prog.fetchMem s4.mem s4.pc = some i4 := by
    rw [hs4_mem, hs4_pc, fetchMem_word _ _ 4 (by omega) hcode hhook hl0, decode_i4]
  -- Step 4: str x5, [x2]
  let s5 := e.prog.evalInst i4 s4
  have hs5 : s5 = { s4 with
      mem := e.state.mem.write64 (addr x.out) (BitVec.ofNat 64 (u64At m x.a - u64At m x.b)),
      pc := e.prog.base + BitVec.ofNat 64 (4 * 5) } := by
    dsimp [s5, i4]
    rw [step_str0 _ _ _ _ (by rw [hs4_x2, hs4_mem]; exact hcan_out), hs4_mem, hs4_x2, hs4_x5, hs4_pc, add_four_mul]
  have hs5_run : s5.status = .Running := by rw [hs5]; exact hs4_run
  have hs5_mem : s5.mem = e.state.mem.write64 (addr x.out) (BitVec.ofNat 64 (u64At m x.a - u64At m x.b)) := by rw [hs5]
  have hs5_pc : s5.pc = e.prog.base + BitVec.ofNat 64 (4 * 5) := by rw [hs5]
  have hs5_x30 : s5.readReg64 (argReg 30) = ret e := by rw [hs5]; exact hs4_x30
  have hs5_sp : s5.sp = e.state.sp := by rw [hs5]; exact hs4_sp
  have hs5_cs : ∀ k, (19 ≤ k ∧ k ≤ 29) ∨ k = 18 → s5.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
    intro k hk; rw [hs5]; exact hs4_cs k hk
  have hapart_img : ∀ q, Within x.out 8 q → ¬Within e.prog.base.toNat e.prog.code.length q := by
    intro q hq hqin
    apply hadm.dataApart q hq
    unfold image
    rw [← hpbase, htext]; exact hqin
  have hl5 : e.prog.CodeLoaded s5.mem := by
    rw [hs5_mem]
    exact codeLoaded_write64 e.prog e.state.mem x.out _ hl0 hapart_img ho_fit
  have hf5 : e.prog.fetchMem s5.mem s5.pc = some i5 := by
    rw [hs5_pc, fetchMem_word _ _ 5 (by omega) hcode hhook hl5, decode_i5]
  -- Step 5: mov x0, #0
  let s6 := e.prog.evalInst i5 s5
  have hs6 : s6 = { (s5.writeReg64 (.gpr 0#5) 0#64) with
      pc := e.prog.base + BitVec.ofNat 64 (4 * 6) } := by
    dsimp [s6, i5]
    rw [step_movz0, hs5_pc, add_four_mul]
  have hs6_run : s6.status = .Running := by rw [hs6]; exact hs5_run
  have hs6_mem : s6.mem = s5.mem := by rw [hs6]; rfl
  have hs6_pc : s6.pc = e.prog.base + BitVec.ofNat 64 (4 * 6) := by rw [hs6]
  have hs6_x0 : s6.readReg64 (argReg 0) = 0#64 := by
    rw [hs6]; exact readReg64_writeReg64_same _ 0#5 (by decide) _
  have hs6_x30 : s6.readReg64 (argReg 30) = ret e := by
    rw [hs6]; exact (readReg64_writeReg64_ne _ (.gpr 0#5) (argReg 30) (by decide) _ (by decide)).trans hs5_x30
  have hs6_sp : s6.sp = e.state.sp := by rw [hs6]; exact hs5_sp
  have hs6_cs : ∀ k, (19 ≤ k ∧ k ≤ 29) ∨ k = 18 → s6.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
    intro k hk
    rw [hs6]; exact (readReg64_writeReg64_ne _ (.gpr 0#5) (argReg k) (gpr_ne_argReg_cs (by decide) hk) _ (by decide)).trans (hs5_cs k hk)
  have hf6 : e.prog.fetchMem s6.mem s6.pc = some i6 := by
    rw [hs6_mem, hs6_pc, fetchMem_word _ _ 6 (by omega) hcode hhook hl5, decode_i6]
  -- Step 6: ret
  let s7 := e.prog.evalInst i6 s6
  have hs7 : s7 = { s6 with pc := ret e } := by
    dsimp [s7, i6]
    rw [step_ret, show Arm64.Reg.gpr 30#5 = argReg 30 from rfl, hs6_x30]
  have hw : DWalk e.prog e.mkEvent 0 e.state s7
      [e.mkEvent i0 e.state, e.mkEvent i1 s1, e.mkEvent i2 s2, e.mkEvent i3 s3,
       e.mkEvent i4 s4, e.mkEvent i5 s5, e.mkEvent i6 s6] := by
    apply DWalk.step hrun0 hf0 (by simp [isReturn, i0])
    rw [depthAfter_flat _ (by decide) (by decide)]
    apply DWalk.step hs1_run hf1 (by simp [isReturn, i1])
    rw [depthAfter_flat _ (by decide) (by decide)]
    apply DWalk.step hs2_run hf2 (by simp [isReturn, i2])
    rw [depthAfter_flat _ (by decide) (by decide)]
    apply DWalk.step hs3_run hf3 (by simp [isReturn, i3])
    rw [depthAfter_flat _ (by decide) (by decide)]
    apply DWalk.step hs4_run hf4 (by simp [isReturn, i4])
    rw [depthAfter_flat _ (by decide) (by decide)]
    apply DWalk.step hs5_run hf5 (by simp [isReturn, i5])
    rw [depthAfter_flat _ (by decide) (by decide)]
    exact DWalk.last hs6_run hf6 (by decide) (by change s7.status = .Running; rw [hs7]; exact hs6_run)
  refine ⟨s7, _, hw, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change s7.status = .Running; rw [hs7]; exact hs6_run
  · change (s7.readReg64 (argReg 0)).toNat = Status.OK
    rw [show s7.readReg64 (argReg 0) = 0#64 from by rw [hs7]; exact hs6_x0]; rfl
  · rw [hs7]
  · rw [hs7]; exact hs6_sp
  · intro k hk19 hk29; rw [hs7]; exact hs6_cs k (Or.inl ⟨hk19, hk29⟩)
  · rw [hs7]; exact hs6_cs 18 (Or.inr rfl)
  · rw [hs7]; exact hs6_mem.trans hs5_mem

private theorem evs_properties (e : Env) (m : Lantern.Reference.Memory) (x : Args)
    (ent : spec.entry m x) (adm : machine.admissible e m x) :
    let evs := [e.mkEvent i0 e.state,
                e.mkEvent i1 (e.prog.evalInst i0 e.state),
                e.mkEvent i2 (e.prog.evalInst i1 (e.prog.evalInst i0 e.state)),
                e.mkEvent i3 (e.prog.evalInst i2 (e.prog.evalInst i1 (e.prog.evalInst i0 e.state))),
                e.mkEvent i4 (e.prog.evalInst i3 (e.prog.evalInst i2 (e.prog.evalInst i1 (e.prog.evalInst i0 e.state)))),
                e.mkEvent i5 (e.prog.evalInst i4 (e.prog.evalInst i3 (e.prog.evalInst i2 (e.prog.evalInst i1 (e.prog.evalInst i0 e.state))))),
                e.mkEvent i6 (e.prog.evalInst i5 (e.prog.evalInst i4 (e.prog.evalInst i3 (e.prog.evalInst i2 (e.prog.evalInst i1 (e.prog.evalInst i0 e.state))))))]
    dataBytes e false evs =
      ((DataAccess.addresses ⟨false, addr x.a, 8⟩ ++ DataAccess.addresses ⟨false, addr x.b, 8⟩).filter
        fun p => !decide (stack e p) && !decide (image e p)) ∧
    dataBytes e true evs =
      ((DataAccess.addresses ⟨true, addr x.out, 8⟩).filter
        fun p => !decide (stack e p) && !decide (image e p)) ∧
    (∀ p ∈ dataBytes e false evs, spec.readable m x p) ∧
    (∀ p ∈ dataBytes e true evs, spec.writable m x p) ∧
    calls e evs = [] ∧
    stackUse e evs = 0 ∧
    evs.length ≤ stepBound m x := by
  rcases ent with ⟨_, _, _, ha_fit, hb_fit, ho_fit⟩
  rcases adm with ⟨⟨hpbase, hcode, htext, heoff, hhook, hmk⟩, hadm⟩
  have hx0 : e.state.readReg64 (.gpr 0#5) = addr x.a := hadm.argRegs 0 (by simp [argsList])
  have hx1 : e.state.readReg64 (.gpr 1#5) = addr x.b := hadm.argRegs 1 (by simp [argsList])
  have hx2 : e.state.readReg64 (.gpr 2#5) = addr x.out := hadm.argRegs 2 (by simp [argsList])
  have hcan_a : e.state.mem.canRead (addr x.a) 8 = true := by
    apply canRead_8_of_1
    intro j hj; exact hadm.readPerm _ (Or.inl (within_of_eq_add ha_fit hj))
  have hcan_b : e.state.mem.canRead (addr x.b) 8 = true := by
    apply canRead_8_of_1
    intro j hj; exact hadm.readPerm _ (Or.inr (within_of_eq_add hb_fit hj))
  have hcan_out : e.state.mem.canWrite (addr x.out) 8 = true := by
    apply canWrite_8_of_1
    intro j hj; exact (hadm.writePerm _ (within_of_eq_add ho_fit hj)).2
  let s1 := e.prog.evalInst i0 e.state
  have hs1 : s1 = { (e.state.writeReg64 (.gpr 3#5) (e.state.mem.read64 (addr x.a))) with
      pc := e.state.pc + 4#64 } := by
    dsimp [s1, i0]; rw [step_ldr0 _ _ _ _ (by rw [hx0]; exact hcan_a), hx0]
  have hs1_sp : s1.sp = e.state.sp := by rw [hs1]; rfl
  have hs1_mem : s1.mem = e.state.mem := by rw [hs1]; rfl
  have hs1_x1 : s1.readReg64 (.gpr 1#5) = addr x.b := by
    rw [hs1]; exact (readReg64_writeReg64_ne _ (.gpr 3#5) (.gpr 1#5) (by decide) _ (by decide)).trans hx1
  have hs1_x2 : s1.readReg64 (.gpr 2#5) = addr x.out := by
    rw [hs1]; exact (readReg64_writeReg64_ne _ (.gpr 3#5) (.gpr 2#5) (by decide) _ (by decide)).trans hx2
  let s2 := e.prog.evalInst i1 s1
  have hs2 : s2 = { (s1.writeReg64 (.gpr 4#5) (e.state.mem.read64 (addr x.b))) with
      pc := s1.pc + 4#64 } := by
    dsimp [s2, i1]; rw [step_ldr0 _ _ _ _ (by rw [hs1_x1, hs1_mem]; exact hcan_b), hs1_x1, hs1_mem]
  have hs2_sp : s2.sp = e.state.sp := by rw [hs2]; exact hs1_sp
  have hs2_mem : s2.mem = e.state.mem := by rw [hs2]; exact hs1_mem
  have hs2_x2 : s2.readReg64 (.gpr 2#5) = addr x.out := by
    rw [hs2]; exact (readReg64_writeReg64_ne _ (.gpr 4#5) (.gpr 2#5) (by decide) _ (by decide)).trans hs1_x2
  let s3 := e.prog.evalInst i2 s2
  have hs3 : s3 = { (s2.writeReg64 (.gpr 5#5) (AddWithCarry64 (s2.readReg64 (.gpr 3#5)) (~~~(s2.readReg64 (.gpr 4#5))) true).1) with
      pstate := (AddWithCarry64 (s2.readReg64 (.gpr 3#5)) (~~~(s2.readReg64 (.gpr 4#5))) true).2,
      pc := s2.pc + 4#64 } := step_subs e.prog s2 5#5 3#5 4#5
  have hs3_sp : s3.sp = e.state.sp := by rw [hs3]; exact hs2_sp
  have hs3_mem : s3.mem = e.state.mem := by rw [hs3]; exact hs2_mem
  have hs3_x2 : s3.readReg64 (.gpr 2#5) = addr x.out := by
    rw [hs3]; exact (readReg64_writeReg64_ne _ (.gpr 5#5) (.gpr 2#5) (by decide) _ (by decide)).trans hs2_x2
  let s4 := e.prog.evalInst i3 s3
  have hs4 : s4 = { (s3.writeReg64 (.gpr 5#5) (if ConditionHolds .HI s3.pstate then s3.readReg64 (.gpr 5#5) else 0#64)) with
      pc := s3.pc + 4#64 } := step_csel_hi_xzr e.prog s3 5#5 5#5
  have hs4_sp : s4.sp = e.state.sp := by rw [hs4]; exact hs3_sp
  have hs4_mem : s4.mem = e.state.mem := by rw [hs4]; exact hs3_mem
  have hs4_x2 : s4.readReg64 (.gpr 2#5) = addr x.out := by
    rw [hs4]; exact (readReg64_writeReg64_ne _ (.gpr 5#5) (.gpr 2#5) (by decide) _ (by decide)).trans hs3_x2
  let s5 := e.prog.evalInst i4 s4
  have hs5 : s5 = { s4 with mem := s4.mem.write64 (addr x.out) (s4.readReg64 (.gpr 5#5)), pc := s4.pc + 4#64 } := by
    dsimp [s5, i4]; rw [step_str0 _ _ _ _ (by rw [hs4_x2, hs4_mem]; exact hcan_out), hs4_x2]
  have hs5_sp : s5.sp = e.state.sp := by rw [hs5]; exact hs4_sp
  let s6 := e.prog.evalInst i5 s5
  have hs6 : s6 = { s5.writeReg64 (.gpr 0#5) 0#64 with pc := s5.pc + 4#64 } := step_movz0 e.prog s5 0#5
  have hs6_sp : s6.sp = e.state.sp := by rw [hs6]; exact hs5_sp
  have hacc0 : dataAccesses i0 e.state = [⟨false, addr x.a, 8⟩] := by
    simp [dataAccesses, i0, evalAddrMode, hx0, Arm64.MemWidth.bytes]
  have hacc1 : dataAccesses i1 s1 = [⟨false, addr x.b, 8⟩] := by
    simp [dataAccesses, i1, evalAddrMode, hs1_x1, Arm64.MemWidth.bytes]
  have hacc2 : dataAccesses i2 s2 = [] := rfl
  have hacc3 : dataAccesses i3 s3 = [] := rfl
  have hacc4 : dataAccesses i4 s4 = [⟨true, addr x.out, 8⟩] := by
    simp [dataAccesses, i4, evalAddrMode, hs4_x2, Arm64.MemWidth.bytes]
  have hacc5 : dataAccesses i5 s5 = [] := rfl
  have hacc6 : dataAccesses i6 s6 = [] := rfl
  have h_in_a : ∀ p ∈ DataAccess.addresses ⟨false, addr x.a, 8⟩, spec.readable m x p := by
    intro p hp
    simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨j, hj, rfl⟩
    exact Or.inl (within_of_eq_add ha_fit hj)
  have h_in_b : ∀ p ∈ DataAccess.addresses ⟨false, addr x.b, 8⟩, spec.readable m x p := by
    intro p hp
    simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨j, hj, rfl⟩
    exact Or.inr (within_of_eq_add hb_fit hj)
  have h_in_out : ∀ p ∈ DataAccess.addresses ⟨true, addr x.out, 8⟩, spec.writable m x p := by
    intro p hp
    simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨j, hj, rfl⟩
    exact within_of_eq_add ho_fit hj
  have hr_eq : dataBytes e false
      [e.mkEvent i0 e.state, e.mkEvent i1 s1, e.mkEvent i2 s2, e.mkEvent i3 s3,
       e.mkEvent i4 s4, e.mkEvent i5 s5, e.mkEvent i6 s6] =
      (DataAccess.addresses ⟨false, addr x.a, 8⟩ ++ DataAccess.addresses ⟨false, addr x.b, 8⟩).filter
        fun p => !decide (stack e p) && !decide (image e p) := by
    unfold dataBytes
    rw [hmk]
    simp [mkEventFn, hacc0, hacc1, hacc2, hacc3, hacc4, hacc5, hacc6]
  have hw_eq : dataBytes e true
      [e.mkEvent i0 e.state, e.mkEvent i1 s1, e.mkEvent i2 s2, e.mkEvent i3 s3,
       e.mkEvent i4 s4, e.mkEvent i5 s5, e.mkEvent i6 s6] =
      (DataAccess.addresses ⟨true, addr x.out, 8⟩).filter
        fun p => !decide (stack e p) && !decide (image e p) := by
    unfold dataBytes
    rw [hmk]
    simp [mkEventFn, hacc0, hacc1, hacc2, hacc3, hacc4, hacc5, hacc6]
  refine ⟨hr_eq, hw_eq, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rw [hr_eq] at hp
    simp only [List.mem_filter, List.mem_append, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not] at hp
    rcases hp with ⟨hpa | hpb, _, _⟩
    · exact h_in_a p hpa
    · exact h_in_b p hpb
  · intro p hp
    rw [hw_eq] at hp
    simp only [List.mem_filter] at hp
    exact h_in_out p hp.1
  · unfold calls; rw [hmk]; simp [mkEventFn, i0, i1, i2, i3, i4, i5, i6]
  · dsimp only [s1, s2, s3, s4, s5, s6] at hs1_sp hs2_sp hs3_sp hs4_sp hs5_sp hs6_sp
    unfold stackUse; rw [hmk]
    simp [mkEventFn, hs1_sp, hs2_sp, hs3_sp, hs4_sp, hs5_sp, hs6_sp]
    have := e.state.sp.isLt; omega
  · simp [stepBound]

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m x ent adm
  obtain ⟨f, evs, hwalk, hevs, _, hx0, hpc, hsp, hcs, hx18, hmem⟩ :=
    run_and_unique e m x ent adm
  have hev := evs_properties e m x ent adm
  rcases ent with ⟨_, _, _, ha_fit, hb_fit, ho_fit⟩
  rcases adm with ⟨_, hadm⟩
  refine ⟨⟨f, project e f evs, ⟨evs, hwalk, rfl⟩⟩, ?_⟩
  intro f' run' ⟨evs', hw', hproj⟩
  subst hproj
  obtain ⟨hf_eq, hevs_eq⟩ := DWalk.unique hw' hwalk
  subst hf_eq; subst hevs_eq
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hpc, hsp, hcs, hx18⟩
  · refine ⟨hx0, ?_⟩
    rw [saturatingSub_u64At]
    dsimp [project]
    rw [hmem]
    have hwr := u64At_write64 e.state.mem x.out (BitVec.ofNat 64 (u64At m x.a - u64At m x.b)) ho_fit
    rw [hwr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := u64At_lt m x.a; omega)]
  · intro p hp
    dsimp [project] at hp
    rw [hevs] at hp
    exact Or.inl (hev.2.2.2.1 p hp)
  · intro p hp
    dsimp [project] at hp
    rw [hevs] at hp
    exact Or.inl (hev.2.2.1 p hp)
  · intro p hnw _ _
    dsimp [project]
    rw [hmem, ← hadm.memory p]
    apply mem_read8_write64_outside
    intro j hj heq
    apply hnw
    rw [heq]; exact within_of_eq_add ho_fit hj
  · intro hne; exact absurd hx0 hne
  · intro hne; exact absurd hx0 hne
  · intro c hc
    dsimp [project] at hc
    rw [hevs, hev.2.2.2.2.1] at hc
    cases hc
  · dsimp [project]
    rw [hevs, hev.2.2.2.2.2.1, show spec.stackBound .arm64 m x = 0 from rfl]
    exact Nat.le_refl 0
  · dsimp [project]
    rw [hevs]
    exact hev.2.2.2.2.2.2
  · rfl

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ x f₁ f₂ r₁ r₂ ent₁ ent₂ adm₁ adm₂ hpub hagree ex₁ ex₂
  let e₁' : Env := e₁
  let e₂' : Env := e₂
  obtain ⟨f₁', evs₁', hw₁', hevs₁', _⟩ := run_and_unique e₁' m₁ x ent₁ adm₁
  obtain ⟨f₂', evs₂', hw₂', hevs₂', _⟩ := run_and_unique e₂' m₂ x ent₂ adm₂
  rcases ex₁ with ⟨evs₁, hw₁, rfl⟩
  rcases ex₂ with ⟨evs₂, hw₂, rfl⟩
  obtain ⟨rfl, rfl⟩ := DWalk.unique hw₁' hw₁
  obtain ⟨rfl, rfl⟩ := DWalk.unique hw₂' hw₂
  have hev₁ := evs_properties e₁' m₁ x ent₁ adm₁
  have hev₂ := evs_properties e₂' m₂ x ent₂ adm₂
  rcases hpub with ⟨hbase, htext, _, hbound, _, hsp_eq, _⟩
  have hstk_eq : ∀ p, decide (stack e₁' p) = decide (stack e₂' p) := by
    intro p
    exact decide_eq_decide.mpr (by simp [stack, hsp_eq, hbound, e₁', e₂'])
  have himg_eq : ∀ p, decide (image e₁' p) = decide (image e₂' p) := by
    intro p
    exact decide_eq_decide.mpr (by simp [image, hbase, htext, e₁', e₂'])
  have hpred_eq : (fun p => !decide (stack e₁' p) && !decide (image e₁' p)) =
      (fun p => !decide (stack e₂' p) && !decide (image e₂' p)) := by
    funext p; rw [hstk_eq p, himg_eq p]
  refine ⟨?_, ?_, ?_, rfl, ?_⟩
  · change dataBytes e₁' false evs₁' = dataBytes e₂' false evs₂'
    rw [hevs₁', hevs₂', hev₁.1, hev₂.1, hpred_eq]
  · change dataBytes e₁' true evs₁' = dataBytes e₂' true evs₂'
    rw [hevs₁', hevs₂', hev₁.2.1, hev₂.2.1, hpred_eq]
  · change calls e₁' evs₁' = calls e₂' evs₂'
    rw [hevs₁', hevs₂', hev₁.2.2.2.2.1, hev₂.2.2.2.2.1]
  · change evs₁'.length = evs₂'.length
    rw [hevs₁', hevs₂']
    rfl

private def nvX : Args := ⟨0x2000, 0x2010, 0x2020⟩
private def nvBase : BitVec 64 := 0x1000#64
private def nvSp : BitVec 64 := 0x3000#64
private def nvCode : List (BitVec 8) := words0.toList.flatMap Arm64.Program.wordToBytesLE
private def nvProg : Arm64.Program :=
  { base := nvBase, code := nvCode, symbols := [], stubs := [],
    externs := fun _ => none, overrides := fun _ => none }

private def nvMem : Arm64.Memory :=
  ⟨fun a =>
    let off := (a - nvBase).toNat
    if h : off < nvCode.length then
      some (some Perm.rx, nvCode[off]'h)
    else
      some (some { r := true, w := true, x := false, lazyFree := false, anon := true }, 0#8)⟩

private def nvRegs : RegFile :=
  { regs := fun i =>
      if i == 0#5 then addr nvX.a
      else if i == 1#5 then addr nvX.b
      else if i == 2#5 then addr nvX.out
      else 0#64 }

private def nvState : Arm64.State :=
  { regs := nvRegs, sp := nvSp, pc := nvBase, mem := nvMem, status := .Running }

private def nvEnv : Env :=
  { state := nvState
    prog := nvProg
    base := nvBase
    textBytes := nvCode.length
    calleeName := fun _ => ""
    mkEvent := mkEventFn
    stackBytes := 0
    entryOffset := 0 }

theorem nonVacuity : ∃ e m x, spec.entry m x ∧ machine.admissible e m x := by
  refine ⟨nvEnv, fun p => nvMem.read8 p, nvX, ?_, ?_⟩
  · refine ⟨by decide, by decide, by decide, by unfold Fits nvX; decide, by unfold Fits nvX; decide, by unfold Fits nvX; decide⟩
  · refine ⟨⟨rfl, rfl, rfl, rfl, fun _ => rfl, rfl⟩, ?_⟩
    have hlen : nvCode.length = 28 := by decide
    refine ⟨?_, by decide, rfl, rfl, fun _ => rfl, by decide, ?_, ?_, by decide, rfl,
      by decide, ?_, ?_, ?_, ?_, ?_⟩
    · unfold Arm64.Program.CodeLoaded
      refine ⟨by decide, by decide, fun i hi => ?_⟩
      have hi28 : i < nvCode.length := hi
      have hoff : (nvBase + BitVec.ofNat 64 i - nvBase).toNat = i := by
        rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      dsimp only [nvEnv, nvState, nvProg]
      have hcell_i : nvMem.cells (nvBase + BitVec.ofNat 64 i) = some (some Perm.rx, nvCode[i]) := by
        dsimp only [nvMem]
        simp only [hoff]
        split
        · rfl
        · contradiction
      change nvMem.read8 (nvBase + BitVec.ofNat 64 i) = nvCode[i] ∧
        nvMem.perm (nvBase + BitVec.ofNat 64 i) = some Perm.rx ∧
        nvMem.isLazyFree (nvBase + BitVec.ofNat 64 i) = false
      simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hcell_i, Perm.rx]
      decide
    · intro i hi
      match i with
      | 0 => rfl | 1 => rfl | 2 => rfl
      | n + 3 => simp [argsList] at hi; omega
    · intro a ha; simp [argsList, nvX] at ha; rcases ha with rfl | rfl | rfl <;> decide
    · intro p ⟨lo, hi⟩; simp [nvState, nvEnv, nvSp] at lo hi; omega
    · intro p ⟨lo, hi⟩ hpc
      dsimp only [nvX] at lo hi
      have hpc2 : p.toNat < nvEnv.base.toNat + nvEnv.textBytes := hpc.2
      simp only [nvEnv, nvBase, hlen, show (0x1000#64).toNat = 0x1000 from rfl] at hpc2
      omega
    · intro p ⟨lo, hi⟩; simp [nvState, nvEnv, nvSp] at lo hi; omega
    · intro p hp
      have hp_lo : 0x1000 + 28 ≤ p.toNat := by
        rcases hp with ⟨lo, hi⟩ | ⟨lo, hi⟩ <;> simp [nvX] at lo hi <;> omega
      have hno : ¬((p - nvBase).toNat < nvCode.length) := by
        rw [hlen, BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [show nvBase.toNat = 0x1000 from rfl]; omega))]
        rw [show nvBase.toNat = 0x1000 from rfl]; omega
      have hcell : nvMem.cells p = some (some { r := true, w := true, x := false, lazyFree := false, anon := true }, 0#8) := by
        dsimp only [nvMem]; simp only [hno, ↓reduceDIte]
      dsimp only [nvEnv, nvState]
      simp [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
        Arm64.Memory.perm, Arm64.Memory.isLazyFree, Perm.rwx, hcell]
    · intro p ⟨lo, hi⟩
      dsimp only [nvX] at lo hi
      have hno : ¬((p - nvBase).toNat < nvCode.length) := by
        rw [hlen, BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [show nvBase.toNat = 0x1000 from rfl]; omega))]
        rw [show nvBase.toNat = 0x1000 from rfl]; omega
      have hcell : nvMem.cells p = some (some { r := true, w := true, x := false, lazyFree := false, anon := true }, 0#8) := by
        dsimp only [nvMem]; simp only [hno, ↓reduceDIte]
      dsimp only [nvEnv, nvState]
      simp [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm,
        Arm64.Memory.allNoLazyFree, Arm64.Memory.perm, Arm64.Memory.isLazyFree, Perm.rwx, hcell]

end Lantern.ARM64.lantern_saturating_sub
