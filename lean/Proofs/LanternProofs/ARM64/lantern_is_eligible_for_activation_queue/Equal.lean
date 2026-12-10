import LanternReference.IsEligibleForActivationQueue
import LanternModels.ARM64.lantern_is_eligible_for_activation_queueImage
import LanternProofs.ARM64.Contract
import LanternProofs.ARM64.Helpers

/-!
Formal verification of `lantern_is_eligible_for_activation_queue` on ARM64 (`Armv8.0-A`, AAPCS64),
across all 8 forks (`phase0`..`gloas`), both presets (`mainnet`, `minimal`), and all 3 OSes
(`linux`, `windows`, `macos`), covering all 7 guarantee groups of `ARCHITECTURE.md` section 8.
-/
namespace Lantern.Proofs.ARM64.lantern_is_eligible_for_activation_queue

open Arm64
open Lantern.Models
open Lantern.Models.ARM64
open Lantern.Models.ARM64.lantern_is_eligible_for_activation_queue
open Lantern.Reference
open Lantern.Reference.IsEligibleForActivationQueue
open Lantern.Contract
open Lantern.Proofs.ARM64.Contract
open Lantern.Proofs.ARM64.Helpers

abbrev Args := Lantern.Reference.IsEligibleForActivationQueue.Args

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 11

def variantWords (v : Variant) : Array (BitVec 32) :=
  if v.imageIdx = 0 then words0 else words1

def forkWords (fk : Fork) : Array (BitVec 32) :=
  if 5 ≤ fk.number then words1 else words0

theorem variantWords_eq_forkWords {v : Variant} (hv : v ∈ variants) :
    ∀ fk, v.fork = some fk → variantWords v = forkWords fk := by
  intro fk hfk
  simp only [variants, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                 rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases hfk <;> rfl

def mkEvent (inst : Arm64.Instr) (s : Arm64.State) : Event :=
  { pc := s.pc
    low := s.sp
    accesses := dataAccesses inst s
    target := if isCall inst then some s.pc else none }

def HasImage (e : Contract.Env) (v : Variant) : Prop :=
  e.prog = Arm64.Program.ofWords e.base (variantWords v).toList ∧
  e.textBytes = 44 ∧
  e.entryOffset = 0 ∧
  e.mkEvent = mkEvent

def fixEnv (e : Contract.Env) : Prop :=
  ∃ v ∈ variants, HasImage e v

def VariantMatch (e : Contract.Env) (p : Preset) (fk : Fork) : Prop :=
  ∃ v ∈ variants, v.preset = p ∧ v.fork = some fk ∧ HasImage e v

def machine : Lantern.Contract.Machine Args :=
  let base := Lantern.Proofs.ARM64.Contract.machine spec argsList fixEnv
  { base with admissible := fun e m a => base.admissible e m a ∧ VariantMatch e a.preset a.fork }

private def i0 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 2#5) (.Offset (.gpr 0#5) 96#64)
private def i1 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 3#5) (.Offset (.gpr 0#5) 80#64)
private def i2 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 4#5) 0x4000#16 0
private def i3 : Arm64.Instr := .moveWide .W64 .MOVK (.gpr 4#5) 0x7359#16 16
private def i4 : Arm64.Instr := .moveWide .W64 .MOVK (.gpr 4#5) 0x7#16 32
private def i5 : Arm64.Instr := .addSubImm .W64 .ADDS .xzr (.gpr 2#5) 1#12 false
private def i6 : Arm64.Instr := .condCompareReg .W64 true (.gpr 3#5) (.gpr 4#5) 0#4 .EQ
private def i7 (isElectra : Bool) : Arm64.Instr :=
  .condSelect .W64 .CSINC (.gpr 5#5) .xzr .xzr (if isElectra then .CC else .NE)
private def i8 : Arm64.Instr := .str .X64 (.gpr 5#5) (.Offset (.gpr 1#5) 0#64)
private def i9 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0
private def i10 : Arm64.Instr := .ret (.gpr 30#5)

private theorem dec_words0_0 : Arm64.decode words0[0] = some i0 := by decide
private theorem dec_words0_1 : Arm64.decode words0[1] = some i1 := by decide
private theorem dec_words0_2 : Arm64.decode words0[2] = some i2 := by decide
private theorem dec_words0_3 : Arm64.decode words0[3] = some i3 := by decide
private theorem dec_words0_4 : Arm64.decode words0[4] = some i4 := by decide
private theorem dec_words0_5 : Arm64.decode words0[5] = some i5 := by decide
private theorem dec_words0_6 : Arm64.decode words0[6] = some i6 := by decide
private theorem dec_words0_7 : Arm64.decode words0[7] = some (i7 false) := by decide
private theorem dec_words0_8 : Arm64.decode words0[8] = some i8 := by decide
private theorem dec_words0_9 : Arm64.decode words0[9] = some i9 := by decide
private theorem dec_words0_10 : Arm64.decode words0[10] = some i10 := by decide

private theorem dec_words1_0 : Arm64.decode words1[0] = some i0 := by decide
private theorem dec_words1_1 : Arm64.decode words1[1] = some i1 := by decide
private theorem dec_words1_2 : Arm64.decode words1[2] = some i2 := by decide
private theorem dec_words1_3 : Arm64.decode words1[3] = some i3 := by decide
private theorem dec_words1_4 : Arm64.decode words1[4] = some i4 := by decide
private theorem dec_words1_5 : Arm64.decode words1[5] = some i5 := by decide
private theorem dec_words1_6 : Arm64.decode words1[6] = some i6 := by decide
private theorem dec_words1_7 : Arm64.decode words1[7] = some (i7 true) := by decide
private theorem dec_words1_8 : Arm64.decode words1[8] = some i8 := by decide
private theorem dec_words1_9 : Arm64.decode words1[9] = some i9 := by decide
private theorem dec_words1_10 : Arm64.decode words1[10] = some i10 := by decide

private theorem forkWords_size (fk : Fork) : (forkWords fk).size = 11 := by
  unfold forkWords
  by_cases hfk : 5 ≤ fk.number <;> simp [hfk] <;> decide

private theorem dec_forkWord (fk : Fork) (idx : Fin 11) :
    Arm64.decode ((forkWords fk)[idx.val]'(by rw [forkWords_size]; exact idx.isLt)) =
      some (match idx.val with
        | 0 => i0 | 1 => i1 | 2 => i2 | 3 => i3 | 4 => i4 | 5 => i5
        | 6 => i6 | 7 => i7 (decide (5 ≤ fk.number)) | 8 => i8 | 9 => i9 | _ => i10) := by
  unfold forkWords
  rcases idx with ⟨v, hv⟩
  by_cases hfk : 5 ≤ fk.number
  · simp only [hfk, ↓reduceIte, decide_true]
    match v with
    | 0 => exact dec_words1_0 | 1 => exact dec_words1_1 | 2 => exact dec_words1_2
    | 3 => exact dec_words1_3 | 4 => exact dec_words1_4 | 5 => exact dec_words1_5
    | 6 => exact dec_words1_6 | 7 => exact dec_words1_7 | 8 => exact dec_words1_8
    | 9 => exact dec_words1_9 | 10 => exact dec_words1_10 | _ + 11 => omega
  · simp only [hfk, ↓reduceIte, decide_false]
    match v with
    | 0 => exact dec_words0_0 | 1 => exact dec_words0_1 | 2 => exact dec_words0_2
    | 3 => exact dec_words0_3 | 4 => exact dec_words0_4 | 5 => exact dec_words0_5
    | 6 => exact dec_words0_6 | 7 => exact dec_words0_7 | 8 => exact dec_words0_8
    | 9 => exact dec_words0_9 | 10 => exact dec_words0_10 | _ + 11 => omega

/-! ## Memory, BitVec, and Flag Helpers -/

private theorem addr_add_nat (a b : Nat) : addr a + BitVec.ofNat 64 b = addr (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp [addr, BitVec.toNat_add, Nat.mod_add_mod]

private theorem addr_within_sub {base len off j : Nat} (hFits : Fits base len)
    (hOff : off + 8 ≤ len) (hj : j < 8) :
    Within base len (addr (base + off) + BitVec.ofNat 64 j) := by
  rw [addr_add_nat]
  simp only [Within, addr, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by unfold Fits at hFits; omega)]
  omega

private theorem allPerm_of_forall {m : Arm64.Memory} {p : Option Perm → Bool} {base : BitVec 64} :
    ∀ n : Nat, (∀ j < n, p (m.perm (base + BitVec.ofNat 64 j)) = true) →
      m.allPerm p base n = true
  | 0, _ => rfl
  | n + 1, h => by
    simp only [Arm64.Memory.allPerm, Bool.and_eq_true]
    refine ⟨by simpa using h 0 (by omega), allPerm_of_forall n fun j hj => ?_⟩
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm 1 j]
    exact h (j + 1) (by omega)

private theorem allNoLazyFree_of_canRead1 {m : Arm64.Memory} {base : BitVec 64} :
    ∀ n : Nat, (∀ j < n, m.canRead (base + BitVec.ofNat 64 j) 1 = true) →
      m.allNoLazyFree base n = true
  | 0, _ => rfl
  | n + 1, h => by
    simp only [Arm64.Memory.allNoLazyFree, Bool.and_eq_true]
    refine ⟨?_, allNoLazyFree_of_canRead1 n fun j hj => ?_⟩
    · have h0 := h 0 (by omega)
      simp only [Arm64.Memory.canRead, Arm64.Memory.allNoLazyFree, Bool.and_eq_true,
        Bool.and_true, BitVec.add_zero] at h0
      exact h0.2
    · rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm 1 j]
      exact h (j + 1) (by omega)

private theorem canRead8_of_canRead1 (m : Arm64.Memory) (base : BitVec 64)
    (h : ∀ j < 8, m.canRead (base + BitVec.ofNat 64 j) 1 = true) :
    m.canRead base 8 = true := by
  simp only [Arm64.Memory.canRead, Bool.and_eq_true]
  refine ⟨allPerm_of_forall 8 fun j hj => ?_, allNoLazyFree_of_canRead1 8 h⟩
  have hj1 := h j hj
  simp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Bool.and_eq_true, Bool.and_true] at hj1
  exact hj1.1

private theorem canWrite8_of_canWrite1 (m : Arm64.Memory) (base : BitVec 64)
    (h : ∀ j < 8, m.canWrite (base + BitVec.ofNat 64 j) 1 = true) :
    m.canWrite base 8 = true := by
  apply allPerm_of_forall 8
  intro j hj
  have hj1 := h j hj
  simp only [Arm64.Memory.canWrite, Arm64.Memory.allPerm, Bool.and_true] at hj1
  exact hj1

private theorem bv8_append_toNat {n : Nat} (hi : BitVec n) (lo : BitVec 8) :
    (hi ++ lo).toNat = hi.toNat * 256 + lo.toNat := by
  have hEq : hi ++ lo = (hi.setWidth (n + 8) <<< 8) ||| lo.setWidth (n + 8) := by
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    rw [BitVec.getLsbD_or, BitVec.getLsbD_append, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth]
    by_cases h8 : k < 8
    · simp [h8, hk]
    · simp [h8, show 8 ≤ k by omega, hk, show k - 8 < n + 8 by omega]
  have hAnd : (hi.setWidth (n + 8) <<< 8) &&& lo.setWidth (n + 8) = 0 := by
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    rw [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
      show (0 : BitVec (n + 8)).getLsbD k = false by simp]
    by_cases h8 : k < 8
    · have hLt : ¬(8 ≤ k) := by omega
      simp [hLt]
    · have hLo : lo.getLsbD k = false := BitVec.getLsbD_of_ge _ _ (by omega)
      simp [hLo]
  have hAdd := BitVec.add_eq_or_of_and_eq_zero _ _ hAnd
  rw [hEq, ← hAdd, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
    BitVec.toNat_setWidth]
  have hHi : hi.toNat < 2 ^ n := hi.isLt
  have hLo : lo.toNat < 256 := lo.isLt
  have hPowLe : 2 ^ n ≤ 2 ^ (n + 8) := Nat.pow_le_pow_right (by decide) (by omega)
  have hPowLo : 256 ≤ 2 ^ (n + 8) := by
    rw [show (256 : Nat) = 2 ^ 8 by decide]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hHiLt : hi.toNat < 2 ^ (n + 8) := Nat.lt_of_lt_of_le hHi hPowLe
  have hLoLt : lo.toNat < 2 ^ (n + 8) := Nat.lt_of_lt_of_le hLo hPowLo
  have hMulLt : hi.toNat * 256 < 2 ^ (n + 8) := by
    rw [Nat.pow_add, show 2 ^ 8 = 256 by decide]
    exact Nat.mul_lt_mul_of_pos_right hHi (by decide)
  have hPowSum : hi.toNat * 256 + lo.toNat < 2 ^ (n + 8) := by
    calc hi.toNat * 256 + lo.toNat < hi.toNat * 256 + 256 := Nat.add_lt_add_left hLo _
      _ = (hi.toNat + 1) * 256 := by omega
      _ ≤ 2 ^ n * 256 := Nat.mul_le_mul_right 256 hHi
      _ = 2 ^ (n + 8) := by rw [Nat.pow_add, show 2 ^ 8 = 256 by decide]
  rw [Nat.mod_eq_of_lt hHiLt, Nat.mod_eq_of_lt hLoLt,
    Nat.shiftLeft_eq, show 2 ^ 8 = 256 by decide,
    Nat.mod_eq_of_lt hMulLt, Nat.mod_eq_of_lt hPowSum]

private theorem read64_toNat_eq (mem : Arm64.Memory) (m : Lantern.Reference.Memory)
    (hm : ∀ p, mem.read8 p = m p) (a : Nat) :
    (mem.read64 (addr a)).toNat = u64At m a := by
  have hb : ∀ j : Nat, (mem.read8 (addr a + BitVec.ofNat 64 j)).toNat = (byteAt m (a + j)).toNat :=
    fun j => by rw [addr_add_nat, hm, byteAt, UInt8.toNat_toBitVec]
  simp only [Arm64.Memory.read64, u64At, readLE]
  rw [bv8_append_toNat, bv8_append_toNat, bv8_append_toNat, bv8_append_toNat,
    bv8_append_toNat, bv8_append_toNat, bv8_append_toNat]
  have b0 := hb 0; have b1 := hb 1; have b2 := hb 2; have b3 := hb 3
  have b4 := hb 4; have b5 := hb 5; have b6 := hb 6; have b7 := hb 7
  simp only [Nat.add_zero] at b0
  simp only [Nat.add_assoc, Nat.reduceAdd, b0, b1, b2, b3, b4, b5, b6, b7]
  omega

private theorem read8_write8_eq (m : Arm64.Memory) (a : BitVec 64) (v : BitVec 8) :
    (m.write8 a v).read8 a = v := by
  simp [Arm64.Memory.read8, Arm64.Memory.write8]

private theorem read8_write8_ne (m : Arm64.Memory) {a p : BitVec 64} (v : BitVec 8) (h : p ≠ a) :
    (m.write8 a v).read8 p = m.read8 p := by
  simp [Arm64.Memory.read8, Arm64.Memory.write8, h]

private theorem perm_write8 (m : Arm64.Memory) (a p : BitVec 64) (v : BitVec 8) :
    (m.write8 a v).perm p = m.perm p := by
  by_cases hpa : p = a
  · subst hpa
    simp only [Arm64.Memory.perm, Arm64.Memory.write8, Arm64.Memory.rawPerm, ite_true]
    cases hc : m.cells p with
    | none => rfl
    | some cell =>
      rcases cell with ⟨op, _⟩
      cases op <;> rfl
  · simp [Arm64.Memory.perm, Arm64.Memory.write8, hpa]

private theorem isLazyFree_write8_false (m : Arm64.Memory) (a p : BitVec 64) (v : BitVec 8)
    (h : m.isLazyFree p = false) :
    (m.write8 a v).isLazyFree p = false := by
  by_cases hpa : p = a
  · subst hpa
    unfold Arm64.Memory.isLazyFree Arm64.Memory.write8
    cases hc : m.rawPerm p <;> simp
  · simpa [Arm64.Memory.isLazyFree, Arm64.Memory.write8, hpa] using h

private theorem perm_write64 (m : Arm64.Memory) (a p : BitVec 64) (v : BitVec 64) :
    (m.write64 a v).perm p = m.perm p := by
  simp only [Arm64.Memory.write64, perm_write8]

private theorem isLazyFree_write64_false (m : Arm64.Memory) (a p : BitVec 64) (v : BitVec 64)
    (h : m.isLazyFree p = false) :
    (m.write64 a v).isLazyFree p = false := by
  simp only [Arm64.Memory.write64]
  exact isLazyFree_write8_false _ _ _ _ (isLazyFree_write8_false _ _ _ _ (isLazyFree_write8_false _ _ _ _
    (isLazyFree_write8_false _ _ _ _ (isLazyFree_write8_false _ _ _ _ (isLazyFree_write8_false _ _ _ _
      (isLazyFree_write8_false _ _ _ _ (isLazyFree_write8_false _ _ _ _ h)))))))

private theorem read8_write64_outside (m : Arm64.Memory) (base : Nat) (hFits : Fits base 8)
    (v : BitVec 64) (p : BitVec 64) (hOut : ¬Within base 8 p) :
    (m.write64 (addr base) v).read8 p = m.read8 p := by
  have hNe : ∀ j < 8, p ≠ addr base + BitVec.ofNat 64 j := by
    intro j hj heq
    apply hOut
    rw [heq]
    exact addr_within_sub hFits (off := 0) (by omega) hj
  simp only [Arm64.Memory.write64]
  rw [read8_write8_ne _ _ (hNe 7 (by omega)), read8_write8_ne _ _ (hNe 6 (by omega)),
    read8_write8_ne _ _ (hNe 5 (by omega)), read8_write8_ne _ _ (hNe 4 (by omega)),
    read8_write8_ne _ _ (hNe 3 (by omega)), read8_write8_ne _ _ (hNe 2 (by omega)),
    read8_write8_ne _ _ (hNe 1 (by omega)), read8_write8_ne _ _ (hNe 0 (by omega))]

private theorem read8_write64_byte (m : Arm64.Memory) (base : Nat) (hFits : Fits base 8)
    (v : BitVec 64) (j : Nat) (hj : j < 8) :
    (m.write64 (addr base) v).read8 (addr (base + j)) = v.extractLsb' (8 * j) 8 := by
  have hInj : ∀ k < 8, k ≠ j → addr (base + j) ≠ addr base + BitVec.ofNat 64 k := by
    intro k hk hne heq
    rw [addr_add_nat] at heq
    have ht := congrArg BitVec.toNat heq
    simp only [addr, BitVec.toNat_ofNat] at ht
    rw [Nat.mod_eq_of_lt (by unfold Fits at hFits; omega),
      Nat.mod_eq_of_lt (by unfold Fits at hFits; omega)] at ht
    omega
  simp only [Arm64.Memory.write64]
  have h01234567 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases h01234567 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [read8_write8_ne _ _ (hInj 7 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 6 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 5 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 4 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 3 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 2 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 1 (by omega) (by omega)),
      show addr (base + 0) = addr base + 0#64 by simp, read8_write8_eq]
  · rw [read8_write8_ne _ _ (hInj 7 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 6 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 5 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 4 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 3 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 2 (by omega) (by omega)),
      show addr (base + 1) = addr base + 1#64 by exact (addr_add_nat base 1).symm, read8_write8_eq]
  · rw [read8_write8_ne _ _ (hInj 7 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 6 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 5 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 4 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 3 (by omega) (by omega)),
      show addr (base + 2) = addr base + 2#64 by exact (addr_add_nat base 2).symm, read8_write8_eq]
  · rw [read8_write8_ne _ _ (hInj 7 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 6 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 5 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 4 (by omega) (by omega)),
      show addr (base + 3) = addr base + 3#64 by exact (addr_add_nat base 3).symm, read8_write8_eq]
  · rw [read8_write8_ne _ _ (hInj 7 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 6 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 5 (by omega) (by omega)),
      show addr (base + 4) = addr base + 4#64 by exact (addr_add_nat base 4).symm, read8_write8_eq]
  · rw [read8_write8_ne _ _ (hInj 7 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 6 (by omega) (by omega)),
      show addr (base + 5) = addr base + 5#64 by exact (addr_add_nat base 5).symm, read8_write8_eq]
  · rw [read8_write8_ne _ _ (hInj 7 (by omega) (by omega)),
      show addr (base + 6) = addr base + 6#64 by exact (addr_add_nat base 6).symm, read8_write8_eq]
  · rw [show addr (base + 7) = addr base + 7#64 by exact (addr_add_nat base 7).symm, read8_write8_eq]

private theorem holdsU64_write64 (m : Arm64.Memory) (base : Nat) (hFits : Fits base 8)
    (b : Bool) :
    HoldsU64 (m.write64 (addr base) (if b then 1#64 else 0#64)).read8 base (if b then 1 else 0) := by
  refine ⟨by cases b <;> decide, ?_⟩
  change u64At (fun p => (m.write64 (addr base) (if b then 1#64 else 0#64)).read8 p) base =
    if b then 1 else 0
  have hb : ∀ j < 8, (byteAt (fun p => (m.write64 (addr base) (if b then 1#64 else 0#64)).read8 p)
      (base + j)).toNat = ((if b then 1#64 else 0#64).extractLsb' (8 * j) 8).toNat := fun j hj => by
    simp only [byteAt, read8_write64_byte m base hFits _ j hj]; rfl
  have b0 := hb 0 (by omega); have b1 := hb 1 (by omega)
  have b2 := hb 2 (by omega); have b3 := hb 3 (by omega)
  have b4 := hb 4 (by omega); have b5 := hb 5 (by omega)
  have b6 := hb 6 (by omega); have b7 := hb 7 (by omega)
  simp only [Nat.add_zero] at b0
  simp only [u64At, readLE, Nat.add_assoc, Nat.reduceAdd, b0, b1, b2, b3, b4, b5, b6, b7]
  cases b <;> decide

private theorem addWithCarry64_inc_z (x : BitVec 64) :
    (AddWithCarry64 x 1#64 false).2.z = decide (x.toNat = 2 ^ 64 - 1) := by
  have hres := addWithCarry64_false_res x 1#64
  simp only [AddWithCarry64] at hres ⊢
  rw [hres]
  cases hbeq : (x + 1#64 == 0#64)
  · simp only [beq_eq_false_iff_ne] at hbeq
    symm; rw [decide_eq_false_iff_not]
    intro h
    apply hbeq
    apply BitVec.eq_of_toNat_eq
    have hx := x.isLt
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, h]
  · simp only [beq_iff_eq] at hbeq
    have htn := congrArg BitVec.toNat hbeq
    have hx := x.isLt
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at htn
    symm; rw [decide_eq_true_eq]; omega

private theorem addWithCarry64_sub_c (x y : BitVec 64) :
    (AddWithCarry64 x (~~~y) true).2.c = decide (y.toNat ≤ x.toNat) := by
  simp only [AddWithCarry64, ite_true]
  have hNot : (~~~y).toNat = 2 ^ 64 - 1 - y.toNat := by simp [BitVec.toNat_not]
  have hx : x.toNat < 2 ^ 64 := x.isLt
  have hy : y.toNat < 2 ^ 64 := y.isLt
  have hSum : (1#65 + ((~~~y).zeroExtend 65 + x.zeroExtend 65)).toNat = 2 ^ 64 - y.toNat + x.toNat := by
    simp only [BitVec.zeroExtend, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_setWidth]
    rw [hNot, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  rw [BitVec.msb_eq_decide, hSum]
  by_cases hle : y.toNat ≤ x.toNat
  · simp [hle]; omega
  · simp [hle]; omega

private theorem addWithCarry64_sub_z (x y : BitVec 64) :
    (AddWithCarry64 x (~~~y) true).2.z = decide (x.toNat = y.toNat) := by
  simp only [AddWithCarry64, ite_true]
  have hNot : (~~~y).toNat = 2 ^ 64 - 1 - y.toNat := by simp [BitVec.toNat_not]
  have hx : x.toNat < 2 ^ 64 := x.isLt
  have hy : y.toNat < 2 ^ 64 := y.isLt
  have hSum : (1#65 + ((~~~y).zeroExtend 65 + x.zeroExtend 65)).toNat = 2 ^ 64 - y.toNat + x.toNat := by
    simp only [BitVec.zeroExtend, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_setWidth]
    rw [hNot, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have hTr : ∀ v : BitVec 64, (v == 0#64) = decide (v.toNat = 0) := fun v => by
    cases hv : v == 0#64
    · simp only [beq_eq_false_iff_ne] at hv
      simp only [Bool.false_eq, decide_eq_false_iff_not]
      intro h; exact hv (BitVec.eq_of_toNat_eq (by simpa using h))
    · simp only [beq_iff_eq] at hv; subst hv; decide
  simp only [BitVec.zeroExtend] at hSum
  rw [hTr]; simp only [BitVec.truncate, BitVec.toNat_setWidth, hSum]
  by_cases heq : x.toNat = y.toNat
  · have hy2 : y.toNat ≤ 2 ^ 64 := by omega
    simp [heq, hy2]
  · simp [heq]; omega

private theorem regFile_read_write_ne (rf : RegFile) {i j : BitVec 5} (v : BitVec 64) (h : i ≠ j) :
    (rf.write j v).read i = rf.read i := by
  simp [RegFile.read, RegFile.write, h]

private theorem regFile_read_write_same (rf : RegFile) (i : BitVec 5) (v : BitVec 64) :
    (rf.write i v).read i = v := by
  simp [RegFile.read, RegFile.write]

private theorem dwalk_last_eq (prog : Arm64.Program) (mkEv : Arm64.Instr → Arm64.State → Event)
    {s s' : Arm64.State} {i : Arm64.Instr}
    (running : s.status = .Running) (fetched : prog.fetchMem s.mem s.pc = some i)
    (isret : isReturn i = true) (hs' : s' = prog.evalInst i s) (alive : s'.status = .Running) :
    DWalk prog mkEv 0 s s' [mkEv i s] := by
  subst hs'; exact .last running fetched isret alive

private theorem dwalk_step_eq (prog : Arm64.Program) (mkEv : Arm64.Instr → Arm64.State → Event)
    {d : Nat} {s s1 t : Arm64.State} {i : Arm64.Instr} {evs : List Event}
    (running : s.status = .Running) (fetched : prog.fetchMem s.mem s.pc = some i)
    (inner : ¬(isReturn i = true ∧ d = 0)) (hs1 : s1 = prog.evalInst i s)
    (rest : DWalk prog mkEv (depthAfter i d) s1 t evs) :
    DWalk prog mkEv d s t (mkEv i s :: evs) := by
  subst hs1; exact .step running fetched inner rest

private theorem fetchAt (e : Env) (mem : Arm64.Memory) (fk : Fork) (idx : Fin 11)
    (hProg : e.prog = Arm64.Program.ofWords e.base (forkWords fk).toList)
    (hLoad : e.prog.CodeLoaded mem) :
    e.prog.fetchMem mem (e.base + BitVec.ofNat 64 (4 * idx.val)) =
      some (match idx.val with
        | 0 => i0 | 1 => i1 | 2 => i2 | 3 => i3 | 4 => i4 | 5 => i5
        | 6 => i6 | 7 => i7 (decide (5 ≤ fk.number)) | 8 => i8 | 9 => i9 | _ => i10) := by
  rw [hProg] at hLoad ⊢
  rw [fetch_word_at e.base (forkWords fk) mem hLoad ⟨idx.val, by rw [forkWords_size]; exact idx.isLt⟩]
  exact dec_forkWord fk idx

/-! ## Symbolic Execution & Trace Projection -/

private theorem exec_summary (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hEnt : spec.entry m a) (_hFix : fixEnv e) (hVM : VariantMatch e a.preset a.fork)
    (hAdm : Admissible (argsList a) (spec.stackBound .arm64 m a)
      (spec.readable m a) (spec.writable m a) e m) :
    ∃ evs f, DWalk e.prog e.mkEvent 0 e.state f evs ∧
      evs.length = 11 ∧
      (f.readReg64 (argReg 0)).toNat = Status.OK ∧
      Returned e f ∧
      (∀ p, ¬spec.writable m a p → f.mem.read8 p = m p) ∧
      HoldsU64 f.mem.read8 a.out (if eligibleBool m a then 1 else 0) ∧
      (∀ ev ∈ evs, (e.state.sp - ev.low).toNat = 0) ∧
      (∀ ev ∈ evs, ∀ acc ∈ ev.accesses, ∀ p ∈ acc.addresses,
        stack e p ∨ (if acc.write then spec.writable m a p else spec.readable m a p)) ∧
      (project e f evs).reads =
        (([addr (a.validator + 96), addr (a.validator + 80)].flatMap
          fun base => (List.range 8).map fun j => base + BitVec.ofNat 64 j).filter
            fun p => !decide (stack e p) && !decide (image e p)) ∧
      (project e f evs).writes =
        (((List.range 8).map fun j => addr a.out + BitVec.ofNat 64 j).filter
          fun p => !decide (stack e p) && !decide (image e p)) ∧
      (project e f evs).calls = [] := by
  rcases hEnt with ⟨_, hVFits, _, hOFits, _⟩
  rcases hVM with ⟨v, hv, _, hVfk, hImg⟩
  rcases hImg with ⟨hProg0, hText, hOff, hMkEv⟩
  have hProg : e.prog = Arm64.Program.ofWords e.base (forkWords a.fork).toList := by
    rw [hProg0, variantWords_eq_forkWords hv a.fork hVfk]
  have hLoad0 : e.prog.CodeLoaded e.state.mem := hAdm.loaded
  have hPc0 : e.state.pc = e.base + BitVec.ofNat 64 (4 * 0) := by
    rw [hAdm.pc, hOff]
  have hX0 : e.state.readReg64 (argReg 0) = addr a.validator :=
    hAdm.argRegs 0 (by simp [argsList])
  have hX1 : e.state.readReg64 (argReg 1) = addr a.out :=
    hAdm.argRegs 1 (by simp [argsList])
  have hEligRead : ∀ j < 8, spec.readable m a (addr (a.validator + 96) + BitVec.ofNat 64 j) := fun j hj =>
    addr_within_sub hVFits (off := 96) (by omega) hj
  have hBalRead : ∀ j < 8, spec.readable m a (addr (a.validator + 80) + BitVec.ofNat 64 j) := fun j hj =>
    addr_within_sub hVFits (off := 80) (by omega) hj
  have hOutWrite : ∀ j < 8, spec.writable m a (addr a.out + BitVec.ofNat 64 j) := fun j hj => by
    show Within a.out 8 (addr a.out + BitVec.ofNat 64 j)
    simpa using addr_within_sub hOFits (off := 0) (by omega) hj
  have hCanR_elig : e.state.mem.canRead (addr (a.validator + 96)) 8 = true :=
    canRead8_of_canRead1 e.state.mem (addr (a.validator + 96)) fun j hj => hAdm.readPerm _ (hEligRead j hj)
  have hCanR_bal : e.state.mem.canRead (addr (a.validator + 80)) 8 = true :=
    canRead8_of_canRead1 e.state.mem (addr (a.validator + 80)) fun j hj => hAdm.readPerm _ (hBalRead j hj)
  have hCanW_out : e.state.mem.canWrite (addr a.out) 8 = true :=
    canWrite8_of_canWrite1 e.state.mem (addr a.out) fun j hj => (hAdm.writePerm _ (hOutWrite j hj)).2
  have h96 : addr a.validator + 96#64 = addr (a.validator + 96) := by
    apply BitVec.eq_of_toNat_eq; simp [addr, BitVec.toNat_add, Nat.mod_add_mod]
  have h80 : addr a.validator + 80#64 = addr (a.validator + 80) := by
    apply BitVec.eq_of_toNat_eq; simp [addr, BitVec.toNat_add, Nat.mod_add_mod]
  let eligVal := e.state.mem.read64 (addr (a.validator + 96))
  let balVal := e.state.mem.read64 (addr (a.validator + 80))
  let isElectra := decide (5 ≤ a.fork.number)
  -- Step 0: ldr x2, [x0, #96]
  have f0 : e.prog.fetchMem e.state.mem e.state.pc = some i0 := by
    rw [hPc0]; exact fetchAt e e.state.mem a.fork 0 hProg hLoad0
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = e.prog.evalInst i0 e.state := ⟨_, rfl⟩
  have s1_eq : s1 = { e.state with regs := e.state.regs.write 2#5 eligVal, pc := e.base + BitVec.ofNat 64 (4 * 1) } := by
    rw [hs1]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    have hX0' : e.state.regs.read 0#5 = addr a.validator := by
      simpa [argReg, Arm64.State.readReg64] using hX0
    simp only [i0, execLdr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode,
      Arm64.State.readReg64, beq_iff_eq, show (0#5 : BitVec 5) ≠ 31#5 by decide, ite_false,
      hX0', h96, MemWidth.bytes, hCanR_elig, Bool.not_true, Bool.false_eq_true,
      show (2#5 == 31#5) = false from rfl,
      Arm64.Memory.readSized, Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC, hPc0]
    congr 1; rw [BitVec.add_assoc]; rfl
  -- Step 1: ldr x3, [x0, #80]
  have f1 : e.prog.fetchMem s1.mem s1.pc = some i1 := by
    rw [s1_eq]; exact fetchAt e e.state.mem a.fork 1 hProg hLoad0
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = e.prog.evalInst i1 s1 := ⟨_, rfl⟩
  have s1_x0 : s1.readReg64 (.gpr 0#5) = addr a.validator := by
    rw [s1_eq]; simp [Arm64.State.readReg64, regFile_read_write_ne _ _ (by decide : (0#5 : BitVec 5) ≠ 2#5)]
    exact hX0
  have s2_eq : s2 = { s1 with regs := s1.regs.write 3#5 balVal, pc := e.base + BitVec.ofNat 64 (4 * 2) } := by
    rw [hs2]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    simp only [i1, execLdr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, s1_x0, h80,
      MemWidth.bytes, show s1.mem = e.state.mem by rw [s1_eq], hCanR_bal, Bool.not_true,
      Bool.false_eq_true, ite_false, Arm64.Memory.readSized, Arm64.State.writeReg, Arm64.State.writeReg64,
      Arm64.State.advancePC, show s1.pc = e.base + BitVec.ofNat 64 (4 * 1) by rw [s1_eq]]
    congr 1; rw [BitVec.add_assoc]; rfl
  -- Step 2: movz x4, #0x4000
  have f2 : e.prog.fetchMem s2.mem s2.pc = some i2 := by
    rw [s2_eq, s1_eq]; exact fetchAt e e.state.mem a.fork 2 hProg hLoad0
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = e.prog.evalInst i2 s2 := ⟨_, rfl⟩
  have s3_eq : s3 = { s2 with regs := s2.regs.write 4#5 0x4000#64, pc := e.base + BitVec.ofNat 64 (4 * 3) } := by
    rw [hs3]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    simp only [i2, execMoveWide, Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC,
      show s2.pc = e.base + BitVec.ofNat 64 (4 * 2) by rw [s2_eq]]
    rw [show (BitVec.zeroExtend 64 0x4000#16) <<< 0 = 0x4000#64 by decide]
    congr 1; rw [BitVec.add_assoc]; rfl
  -- Step 3: movk x4, #0x7359, lsl #16
  have f3 : e.prog.fetchMem s3.mem s3.pc = some i3 := by
    rw [s3_eq, s2_eq, s1_eq]; exact fetchAt e e.state.mem a.fork 3 hProg hLoad0
  obtain ⟨s4, hs4⟩ : ∃ s4, s4 = e.prog.evalInst i3 s3 := ⟨_, rfl⟩
  have s3_x4 : s3.readReg .W64 (.gpr 4#5) = 0x4000#64 := by
    rw [s3_eq]; simp [Arm64.State.readReg, Arm64.State.readReg64, regFile_read_write_same]
  have s4_eq : s4 = { s3 with regs := s3.regs.write 4#5 0x73594000#64, pc := e.base + BitVec.ofNat 64 (4 * 4) } := by
    rw [hs4]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    simp only [i3, execMoveWide, s3_x4, BitVec.zeroExtend, Arm64.State.writeReg, Arm64.State.writeReg64,
      Arm64.State.advancePC, show s3.pc = e.base + BitVec.ofNat 64 (4 * 3) by rw [s3_eq]]
    rw [show (0x4000#64 &&& ~~~(0xffff#64 <<< 16)) ||| (BitVec.setWidth 64 0x7359#16 <<< 16) = 0x73594000#64 by decide]
    congr 1; rw [BitVec.add_assoc]; rfl
  -- Step 4: movk x4, #0x7, lsl #32
  have f4 : e.prog.fetchMem s4.mem s4.pc = some i4 := by
    rw [s4_eq, s3_eq, s2_eq, s1_eq]; exact fetchAt e e.state.mem a.fork 4 hProg hLoad0
  obtain ⟨s5, hs5⟩ : ∃ s5, s5 = e.prog.evalInst i4 s4 := ⟨_, rfl⟩
  have s4_x4 : s4.readReg .W64 (.gpr 4#5) = 0x73594000#64 := by
    rw [s4_eq]; simp [Arm64.State.readReg, Arm64.State.readReg64, regFile_read_write_same]
  have s5_eq : s5 = { s4 with regs := s4.regs.write 4#5 32000000000#64, pc := e.base + BitVec.ofNat 64 (4 * 5) } := by
    rw [hs5]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    simp only [i4, execMoveWide, s4_x4, BitVec.zeroExtend, Arm64.State.writeReg, Arm64.State.writeReg64,
      Arm64.State.advancePC, show s4.pc = e.base + BitVec.ofNat 64 (4 * 4) by rw [s4_eq]]
    rw [show (0x73594000#64 &&& ~~~(0xffff#64 <<< 32)) ||| (BitVec.setWidth 64 0x7#16 <<< 32) = 32000000000#64 by decide]
    congr 1; rw [BitVec.add_assoc]; rfl
  -- Step 5: cmn x2, #1 (ADDS xzr, x2, #1)
  have f5 : e.prog.fetchMem s5.mem s5.pc = some i5 := by
    rw [s5_eq, s4_eq, s3_eq, s2_eq, s1_eq]; exact fetchAt e e.state.mem a.fork 5 hProg hLoad0
  obtain ⟨s6, hs6⟩ : ∃ s6, s6 = e.prog.evalInst i5 s5 := ⟨_, rfl⟩
  have s5_x2 : s5.readReg64 (.gpr 2#5) = eligVal := by
    rw [s5_eq, Arm64.State.readReg64]; simp only [beq_iff_eq, show (2#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    rw [regFile_read_write_ne _ _ (by decide : (2#5 : BitVec 5) ≠ 4#5), s4_eq,
      regFile_read_write_ne _ _ (by decide : (2#5 : BitVec 5) ≠ 4#5), s3_eq,
      regFile_read_write_ne _ _ (by decide : (2#5 : BitVec 5) ≠ 4#5), s2_eq,
      regFile_read_write_ne _ _ (by decide : (2#5 : BitVec 5) ≠ 3#5), s1_eq, regFile_read_write_same]
  have s6_eq : s6 = { s5 with pstate := (AddWithCarry64 eligVal 1#64 false).2, pc := e.base + BitVec.ofNat 64 (4 * 6) } := by
    rw [hs6]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    simp only [i5, execAddSubImm, Bool.false_eq_true, ↓reduceIte, Arm64.State.readReg, s5_x2,
      evalAddSub, BitVec.zeroExtend, Arm64.State.writeReg, Arm64.State.writeReg64,
      Arm64.State.setPState, Arm64.State.advancePC,
      show (BitVec.setWidth 64 1#12 : BitVec 64) = 1#64 by decide]
    rw [show s5.pc = e.base + BitVec.ofNat 64 (4 * 5) by rw [s5_eq], BitVec.add_assoc]; rfl
  -- Step 6: ccmp x3, x4, #0, eq
  have f6 : e.prog.fetchMem s6.mem s6.pc = some i6 := by
    rw [s6_eq, s5_eq, s4_eq, s3_eq, s2_eq, s1_eq]; exact fetchAt e e.state.mem a.fork 6 hProg hLoad0
  obtain ⟨s7, hs7⟩ : ∃ s7, s7 = e.prog.evalInst i6 s6 := ⟨_, rfl⟩
  have s6_x3 : s6.readReg64 (.gpr 3#5) = balVal := by
    rw [s6_eq, s5_eq, s4_eq, s3_eq, s2_eq, Arm64.State.readReg64]
    simp only [beq_iff_eq, show (3#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    rw [regFile_read_write_ne _ _ (by decide : (3#5 : BitVec 5) ≠ 4#5),
      regFile_read_write_ne _ _ (by decide : (3#5 : BitVec 5) ≠ 4#5),
      regFile_read_write_ne _ _ (by decide : (3#5 : BitVec 5) ≠ 4#5),
      regFile_read_write_same]
  have s6_x4 : s6.readReg64 (.gpr 4#5) = 32000000000#64 := by
    rw [s6_eq, s5_eq, Arm64.State.readReg64]
    simp only [beq_iff_eq, show (4#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    rw [regFile_read_write_same]
  let ps7 : PState :=
    if eligVal.toNat = 2 ^ 64 - 1 then (AddWithCarry64 balVal (~~~32000000000#64) true).2
    else PState.ofBits4 0#4
  have s7_eq : s7 = { s6 with pstate := ps7, pc := e.base + BitVec.ofNat 64 (4 * 7) } := by
    rw [hs7]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    have hCond : ConditionHolds .EQ s6.pstate = decide (eligVal.toNat = 2 ^ 64 - 1) := by
      rw [s6_eq]; simp only [ConditionHolds]; exact addWithCarry64_inc_z eligVal
    simp only [i6, execCondCompare, hCond, Arm64.State.readReg, s6_x3, s6_x4, evalAddSub,
      Arm64.State.setPState, Arm64.State.advancePC,
      show s6.pc = e.base + BitVec.ofNat 64 (4 * 6) by rw [s6_eq]]
    by_cases he : eligVal.toNat = 2 ^ 64 - 1
    · simp only [ps7, he, decide_true, ite_true]
      congr 1; rw [BitVec.add_assoc]; rfl
    · simp only [ps7, he, decide_false, Bool.false_eq_true, ite_false]
      congr 1; rw [BitVec.add_assoc]; rfl
  -- Step 7: cset x5, (hs if isElectra else eq)
  have f7 : e.prog.fetchMem s7.mem s7.pc = some (i7 isElectra) := by
    rw [s7_eq, s6_eq, s5_eq, s4_eq, s3_eq, s2_eq, s1_eq]
    exact fetchAt e e.state.mem a.fork 7 hProg hLoad0
  obtain ⟨s8, hs8⟩ : ∃ s8, s8 = e.prog.evalInst (i7 isElectra) s7 := ⟨_, rfl⟩
  let resBit : BitVec 64 := if eligibleBool m a then 1#64 else 0#64
  have helig_eq : eligVal.toNat = u64At m (a.validator + 96) :=
    read64_toNat_eq e.state.mem m hAdm.memory (a.validator + 96)
  have hbal_eq : balVal.toNat = u64At m (a.validator + 80) :=
    read64_toNat_eq e.state.mem m hAdm.memory (a.validator + 80)
  have h32b : (32000000000#64 : BitVec 64).toNat = 32000000000 := by decide
  have hHoldCond : ConditionHolds (if isElectra then .CC else .NE) ps7 = !(eligibleBool m a) := by
    rw [eligibleBool_eq]
    by_cases he : u64At m (a.validator + 96) = 2 ^ 64 - 1
    · have he' : eligVal.toNat = 2 ^ 64 - 1 := by rw [helig_eq]; exact he
      simp only [ps7, he', ite_true, he, decide_true, Bool.true_and]
      by_cases hfk : 5 ≤ a.fork.number
      · simp only [isElectra, hfk, decide_true, ↓reduceIte, ConditionHolds, addWithCarry64_sub_c, hbal_eq, h32b]
      · simp only [isElectra, hfk, decide_false, Bool.false_eq_true, ↓reduceIte, ConditionHolds, addWithCarry64_sub_z, hbal_eq, h32b]
    · have he' : ¬(eligVal.toNat = 2 ^ 64 - 1) := by rw [helig_eq]; exact he
      simp only [ps7, he', ite_false, he, decide_false, Bool.false_and]
      by_cases hfk : 5 ≤ a.fork.number <;> simp [isElectra, hfk, ConditionHolds, PState.ofBits4]
  have s8_eq : s8 = { s7 with regs := s7.regs.write 5#5 resBit, pc := e.base + BitVec.ofNat 64 (4 * 8) } := by
    rw [hs8]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    simp only [i7, execCondSelect, show s7.pstate = ps7 by rw [s7_eq], hHoldCond,
      Arm64.State.readReg, Arm64.State.readReg64, Arm64.State.writeReg, Arm64.State.writeReg64,
      Arm64.State.advancePC, show s7.pc = e.base + BitVec.ofNat 64 (4 * 7) by rw [s7_eq]]
    cases hEl : eligibleBool m a
    · simp [resBit, hEl, BitVec.add_assoc]
    · simp [resBit, hEl, BitVec.add_assoc]
  -- Step 8: str x5, [x1]
  have f8 : e.prog.fetchMem s8.mem s8.pc = some i8 := by
    rw [s8_eq, s7_eq, s6_eq, s5_eq, s4_eq, s3_eq, s2_eq, s1_eq]
    exact fetchAt e e.state.mem a.fork 8 hProg hLoad0
  obtain ⟨s9, hs9⟩ : ∃ s9, s9 = e.prog.evalInst i8 s8 := ⟨_, rfl⟩
  have s8_x1 : s8.readReg64 (.gpr 1#5) = addr a.out := by
    rw [s8_eq, Arm64.State.readReg64]; simp only [beq_iff_eq, show (1#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    rw [regFile_read_write_ne _ _ (by decide : (1#5 : BitVec 5) ≠ 5#5), s7_eq, s6_eq, s5_eq,
      regFile_read_write_ne _ _ (by decide : (1#5 : BitVec 5) ≠ 4#5), s4_eq,
      regFile_read_write_ne _ _ (by decide : (1#5 : BitVec 5) ≠ 4#5), s3_eq,
      regFile_read_write_ne _ _ (by decide : (1#5 : BitVec 5) ≠ 4#5), s2_eq,
      regFile_read_write_ne _ _ (by decide : (1#5 : BitVec 5) ≠ 3#5), s1_eq,
      regFile_read_write_ne _ _ (by decide : (1#5 : BitVec 5) ≠ 2#5)]
    exact hX1
  have s8_x5 : s8.readReg64 (.gpr 5#5) = resBit := by
    rw [s8_eq, Arm64.State.readReg64]; simp only [beq_iff_eq, show (5#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    rw [regFile_read_write_same]
  have hMem8 : s8.mem = e.state.mem := by
    rw [s8_eq, s7_eq, s6_eq, s5_eq, s4_eq, s3_eq, s2_eq, s1_eq]
  have s9_eq : s9 = { s8 with
      mem := e.state.mem.write64 (addr a.out) resBit,
      pc := e.base + BitVec.ofNat 64 (4 * 9) } := by
    rw [hs9]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    simp only [i8, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode,
      s8_x1, s8_x5, hMem8, MemWidth.bytes, BitVec.add_zero, hCanW_out, Bool.not_true,
      Bool.false_eq_true, ite_false, Arm64.Memory.writeSized, Arm64.State.setMem, Arm64.State.advancePC]
    rw [show s8.pc = e.base + BitVec.ofNat 64 (4 * 8) by rw [s8_eq], BitVec.add_assoc]; rfl
  have hLoad9 : e.prog.CodeLoaded s9.mem := by
    rw [s9_eq, hProg]
    have hl0 : (Arm64.Program.ofWords e.base (forkWords a.fork).toList).CodeLoaded e.state.mem := by
      rw [← hProg]; exact hLoad0
    rw [Arm64.Program.CodeLoaded] at hl0 ⊢
    dsimp only
    refine ⟨hl0.1, hl0.2.1, fun i hi => ?_⟩
    have hc := hl0.2.2 i hi
    have hNotW : ¬spec.writable m a (e.base + BitVec.ofNat 64 i) := by
      intro hw
      apply hAdm.dataApart _ hw
      change Within e.base.toNat e.textBytes (e.base + BitVec.ofNat 64 i)
      have hb : (Arm64.Program.ofWords e.base (forkWords a.fork).toList).base = e.base := rfl
      have hcl : (Arm64.Program.ofWords e.base (forkWords a.fork).toList).code.length = 44 := by
        rw [ofWords_code_length, Array.length_toList, forkWords_size]
      have hlt : i < 44 := by rw [hcl] at hi; exact hi
      have hfit : e.base.toNat + 44 ≤ 2 ^ 64 := by rw [← hcl, ← hb]; exact hl0.2.1
      simp only [Within, BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : e.base.toNat + i < 2 ^ 64), hText]
      omega
    have hOutW : ¬Within a.out 8 (e.base + BitVec.ofNat 64 i) := hNotW
    have hb0 : (Arm64.Program.ofWords e.base (forkWords a.fork).toList).base = e.base := rfl
    rw [hb0] at hc ⊢
    exact ⟨by rw [read8_write64_outside _ _ hOFits _ _ hOutW]; exact hc.1,
      by rw [perm_write64]; exact hc.2.1,
      isLazyFree_write64_false _ _ _ _ hc.2.2⟩
  -- Step 9: movz x0, #0
  have f9 : e.prog.fetchMem s9.mem s9.pc = some i9 := by
    rw [show s9.pc = e.base + BitVec.ofNat 64 (4 * 9) by rw [s9_eq]]
    exact fetchAt e s9.mem a.fork 9 hProg hLoad9
  obtain ⟨s10, hs10⟩ : ∃ s10, s10 = e.prog.evalInst i9 s9 := ⟨_, rfl⟩
  have s10_eq : s10 = { s9 with regs := s9.regs.write 0#5 0#64, pc := e.base + BitVec.ofNat 64 (4 * 10) } := by
    rw [hs10]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    simp only [i9, execMoveWide, Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC,
      show s9.pc = e.base + BitVec.ofNat 64 (4 * 9) by rw [s9_eq]]
    rw [show (BitVec.zeroExtend 64 0#16) <<< 0 = 0#64 by decide]
    congr 1; rw [BitVec.add_assoc]; rfl
  -- Step 10: ret x30
  have f10 : e.prog.fetchMem s10.mem s10.pc = some i10 := by
    rw [show s10.pc = e.base + BitVec.ofNat 64 (4 * 10) by rw [s10_eq], show s10.mem = s9.mem by rw [s10_eq]]
    exact fetchAt e s9.mem a.fork 10 hProg hLoad9
  obtain ⟨s11, hs11⟩ : ∃ s11, s11 = e.prog.evalInst i10 s10 := ⟨_, rfl⟩
  have hRegStep : ∀ (r : BitVec 5), r ≠ 0#5 → r ≠ 2#5 → r ≠ 3#5 → r ≠ 4#5 → r ≠ 5#5 → r ≠ 31#5 →
      s10.readReg64 (.gpr r) = e.state.readReg64 (.gpr r) := by
    intro r h0 h2 h3 h4 h5 h31
    have h1s : s1.readReg64 (.gpr r) = e.state.readReg64 (.gpr r) := by
      rw [s1_eq, Arm64.State.readReg64, Arm64.State.readReg64]
      simp only [beq_iff_eq, h31, ite_false]; exact regFile_read_write_ne _ _ h2
    have h2s : s2.readReg64 (.gpr r) = s1.readReg64 (.gpr r) := by
      rw [s2_eq, Arm64.State.readReg64, Arm64.State.readReg64]
      simp only [beq_iff_eq, h31, ite_false]; exact regFile_read_write_ne _ _ h3
    have h3s : s3.readReg64 (.gpr r) = s2.readReg64 (.gpr r) := by
      rw [s3_eq, Arm64.State.readReg64, Arm64.State.readReg64]
      simp only [beq_iff_eq, h31, ite_false]; exact regFile_read_write_ne _ _ h4
    have h4s : s4.readReg64 (.gpr r) = s3.readReg64 (.gpr r) := by
      rw [s4_eq, Arm64.State.readReg64, Arm64.State.readReg64]
      simp only [beq_iff_eq, h31, ite_false]; exact regFile_read_write_ne _ _ h4
    have h5s : s5.readReg64 (.gpr r) = s4.readReg64 (.gpr r) := by
      rw [s5_eq, Arm64.State.readReg64, Arm64.State.readReg64]
      simp only [beq_iff_eq, h31, ite_false]; exact regFile_read_write_ne _ _ h4
    have h6s : s6.readReg64 (.gpr r) = s5.readReg64 (.gpr r) := by rw [s6_eq, Arm64.State.readReg64, Arm64.State.readReg64]
    have h7s : s7.readReg64 (.gpr r) = s6.readReg64 (.gpr r) := by rw [s7_eq, Arm64.State.readReg64, Arm64.State.readReg64]
    have h8s : s8.readReg64 (.gpr r) = s7.readReg64 (.gpr r) := by
      rw [s8_eq, Arm64.State.readReg64, Arm64.State.readReg64]
      simp only [beq_iff_eq, h31, ite_false]; exact regFile_read_write_ne _ _ h5
    have h9s : s9.readReg64 (.gpr r) = s8.readReg64 (.gpr r) := by rw [s9_eq, Arm64.State.readReg64, Arm64.State.readReg64]
    have h10s : s10.readReg64 (.gpr r) = s9.readReg64 (.gpr r) := by
      rw [s10_eq, Arm64.State.readReg64, Arm64.State.readReg64]
      simp only [beq_iff_eq, h31, ite_false]; exact regFile_read_write_ne _ _ h0
    exact h10s.trans (h9s.trans (h8s.trans (h7s.trans (h6s.trans (h5s.trans (h4s.trans (h3s.trans (h2s.trans h1s))))))))
  have s10_lr : s10.readReg64 (.gpr 30#5) = ret e := by
    rw [ret, show argReg 30 = .gpr 30#5 from rfl]
    exact hRegStep 30#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have s11_eq : s11 = { s10 with pc := ret e } := by
    rw [hs11]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    simp only [i10, s10_lr, Arm64.State.setPC]
  have hSt1 : s1.status = .Running := by rw [s1_eq]; exact hAdm.running
  have hSt2 : s2.status = .Running := by rw [s2_eq]; exact hSt1
  have hSt3 : s3.status = .Running := by rw [s3_eq]; exact hSt2
  have hSt4 : s4.status = .Running := by rw [s4_eq]; exact hSt3
  have hSt5 : s5.status = .Running := by rw [s5_eq]; exact hSt4
  have hSt6 : s6.status = .Running := by rw [s6_eq]; exact hSt5
  have hSt7 : s7.status = .Running := by rw [s7_eq]; exact hSt6
  have hSt8 : s8.status = .Running := by rw [s8_eq]; exact hSt7
  have hSt9 : s9.status = .Running := by rw [s9_eq]; exact hSt8
  have hSt10 : s10.status = .Running := by rw [s10_eq]; exact hSt9
  have hSt11 : s11.status = .Running := by rw [s11_eq]; exact hSt10
  have hSp1 : s1.sp = e.state.sp := by rw [s1_eq]
  have hSp2 : s2.sp = e.state.sp := by rw [s2_eq]; exact hSp1
  have hSp3 : s3.sp = e.state.sp := by rw [s3_eq]; exact hSp2
  have hSp4 : s4.sp = e.state.sp := by rw [s4_eq]; exact hSp3
  have hSp5 : s5.sp = e.state.sp := by rw [s5_eq]; exact hSp4
  have hSp6 : s6.sp = e.state.sp := by rw [s6_eq]; exact hSp5
  have hSp7 : s7.sp = e.state.sp := by rw [s7_eq]; exact hSp6
  have hSp8 : s8.sp = e.state.sp := by rw [s8_eq]; exact hSp7
  have hSp9 : s9.sp = e.state.sp := by rw [s9_eq]; exact hSp8
  have hSp10 : s10.sp = e.state.sp := by rw [s10_eq]; exact hSp9
  let evs : List Event :=
    [mkEvent i0 e.state, mkEvent i1 s1, mkEvent i2 s2, mkEvent i3 s3, mkEvent i4 s4,
     mkEvent i5 s5, mkEvent i6 s6, mkEvent (i7 isElectra) s7, mkEvent i8 s8, mkEvent i9 s9,
     mkEvent i10 s10]
  have hWalk : DWalk e.prog e.mkEvent 0 e.state s11 evs := by
    rw [hMkEv]
    exact dwalk_step_eq e.prog mkEvent hAdm.running f0 (by simp [isReturn, i0]) hs1
      (dwalk_step_eq e.prog mkEvent hSt1 f1 (by simp [isReturn, i1]) hs2
        (dwalk_step_eq e.prog mkEvent hSt2 f2 (by simp [isReturn, i2]) hs3
          (dwalk_step_eq e.prog mkEvent hSt3 f3 (by simp [isReturn, i3]) hs4
            (dwalk_step_eq e.prog mkEvent hSt4 f4 (by simp [isReturn, i4]) hs5
              (dwalk_step_eq e.prog mkEvent hSt5 f5 (by simp [isReturn, i5]) hs6
                (dwalk_step_eq e.prog mkEvent hSt6 f6 (by simp [isReturn, i6]) hs7
                  (dwalk_step_eq e.prog mkEvent hSt7 f7 (by simp [isReturn, i7]) hs8
                    (dwalk_step_eq e.prog mkEvent hSt8 f8 (by simp [isReturn, i8]) hs9
                      (dwalk_step_eq e.prog mkEvent hSt9 f9 (by simp [isReturn, i9]) hs10
                        (dwalk_last_eq e.prog mkEvent hSt10 f10 (by simp [isReturn, i10]) hs11 hSt11))))))))))
  have hRet : Returned e s11 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [s11_eq]
    · rw [s11_eq, hSp10]
    · intro k hk1 hk2
      rcases (by omega : k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 ∨
          k = 25 ∨ k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      · rw [s11_eq, argReg]
        exact hRegStep _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · rw [s11_eq, show argReg 18 = .gpr 18#5 from rfl]
      exact hRegStep 18#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hX0_f : (s11.readReg64 (argReg 0)).toNat = Status.OK := by
    rw [s11_eq, s10_eq, argReg, Arm64.State.readReg64]
    simp only [beq_iff_eq, show (0#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    rw [regFile_read_write_same]; rfl
  have hMem11 : s11.mem = e.state.mem.write64 (addr a.out) resBit := by
    rw [s11_eq, s10_eq, s9_eq]
  have hUnch : ∀ p, ¬spec.writable m a p → s11.mem.read8 p = m p := by
    intro p hnw
    rw [hMem11, read8_write64_outside _ _ hOFits _ _ hnw, hAdm.memory p]
  have hOut : HoldsU64 s11.mem.read8 a.out (if eligibleBool m a then 1 else 0) := by
    rw [hMem11]
    exact holdsU64_write64 e.state.mem a.out hOFits (eligibleBool m a)
  refine ⟨evs, s11, hWalk, by simp [evs], hX0_f, hRet, hUnch, hOut, ?_, ?_, ?_, ?_, ?_⟩
  · intro ev hev
    simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [mkEvent, hSp1, hSp2, hSp3, hSp4, hSp5, hSp6, hSp7, hSp8, hSp9, hSp10]
  · intro ev hev acc hacc p hp
    simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [mkEvent, dataAccesses, evalAddrMode, i0, show e.state.readReg64 (.gpr 0#5) = addr a.validator from hX0,
        h96, List.mem_singleton] at hacc
      subst hacc
      simp only [DataAccess.addresses, MemWidth.bytes, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨j, hj, rfl⟩
      exact Or.inr (hEligRead j hj)
    · simp only [mkEvent, dataAccesses, evalAddrMode, i1, s1_x0, h80, List.mem_singleton] at hacc
      subst hacc
      simp only [DataAccess.addresses, MemWidth.bytes, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨j, hj, rfl⟩
      exact Or.inr (hBalRead j hj)
    · simp [mkEvent, dataAccesses, i2] at hacc
    · simp [mkEvent, dataAccesses, i3] at hacc
    · simp [mkEvent, dataAccesses, i4] at hacc
    · simp [mkEvent, dataAccesses, i5] at hacc
    · simp [mkEvent, dataAccesses, i6] at hacc
    · simp [mkEvent, dataAccesses, i7] at hacc
    · simp only [mkEvent, dataAccesses, evalAddrMode, i8, s8_x1, BitVec.add_zero, List.mem_singleton] at hacc
      subst hacc
      simp only [DataAccess.addresses, MemWidth.bytes, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨j, hj, rfl⟩
      exact Or.inr (hOutWrite j hj)
    · simp [mkEvent, dataAccesses, i9] at hacc
    · simp [mkEvent, dataAccesses, i10] at hacc
  · simp [project, dataBytes, evs, mkEvent, dataAccesses, evalAddrMode,
      i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10,
      show e.state.readReg64 (.gpr 0#5) = addr a.validator from hX0,
      s1_x0, s8_x1, h96, h80, DataAccess.addresses, MemWidth.bytes]
  · simp [project, dataBytes, evs, mkEvent, dataAccesses, evalAddrMode,
      i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10,
      show e.state.readReg64 (.gpr 0#5) = addr a.validator from hX0,
      s1_x0, s8_x1, h96, h80, DataAccess.addresses, MemWidth.bytes]
  · by_cases hfk : 5 ≤ a.fork.number <;>
      simp [project, calls, evs, mkEvent, isCall, isElectra, hfk, i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10]

/-! ## Top-Level Theorems (`equal`, `publicTrace`, `nonVacuity`) -/

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a hEnt ⟨⟨hFix, hAdm⟩, hVM⟩
  obtain ⟨evs, f, hWalk, hLen, hX0, hRet, hUnch, hOut, hStk, hAcc, _, _, hCalls⟩ :=
    exec_summary e m a hEnt hFix hVM hAdm
  refine ⟨⟨f, project e f evs, evs, hWalk, rfl⟩, ?_⟩
  rintro f' run' ⟨evs', hWalk', hProj'⟩
  obtain ⟨rfl, rfl⟩ := DWalk.unique hWalk hWalk'
  subst hProj'
  refine ⟨⟨⟨hX0, hOut⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩, hRet⟩
  · intro p hp
    simp only [project, dataBytes, List.mem_filter, List.mem_flatMap, Bool.and_eq_true,
      Bool.not_eq_true'] at hp
    rcases hp with ⟨⟨acc, hAccMem, hpAcc⟩, hNotStk, _⟩
    have hWrite : acc.write = true := by
      have := hAccMem.2
      cases hw : acc.write <;> simp_all
    rcases hAccMem.1 with ⟨ev, hev, hax⟩
    have hRes := hAcc ev hev acc hax p hpAcc
    rcases hRes with hS | hW
    · simp only [decide_eq_false_iff_not] at hNotStk; exact absurd hS hNotStk
    · rw [hWrite] at hW; exact Or.inl hW
  · intro p hp
    simp only [project, dataBytes, List.mem_filter, List.mem_flatMap, Bool.and_eq_true,
      Bool.not_eq_true'] at hp
    rcases hp with ⟨⟨acc, hAccMem, hpAcc⟩, hNotStk, _⟩
    have hWrite : acc.write = false := by
      have := hAccMem.2
      cases hw : acc.write <;> simp_all
    rcases hAccMem.1 with ⟨ev, hev, hax⟩
    have hRes := hAcc ev hev acc hax p hpAcc
    rcases hRes with hS | hR
    · simp only [decide_eq_false_iff_not] at hNotStk; exact absurd hS hNotStk
    · rw [hWrite] at hR; exact Or.inl hR
  · intro p hnw _ _
    exact hUnch p hnw
  · intro hnz
    exact absurd hX0 hnz
  · intro _; rfl
  · intro c hc
    change c ∈ (project e f evs).calls at hc
    rw [hCalls] at hc
    cases hc
  · show stackUse e evs ≤ spec.stackBound .arm64 m a
    unfold stackUse
    have hFold : ∀ (l : List Event) (acc : Nat),
        acc ≤ 0 → (∀ ev ∈ l, (e.state.sp - ev.low).toNat = 0) →
        (l.map fun ev => (e.state.sp - ev.low).toNat).foldl max acc ≤ 0 := by
      intro l
      induction l with
      | nil => intro acc ha _; exact ha
      | cons hd tl ih =>
        intro acc ha hl
        apply ih
        · dsimp only; rw [hl hd (by simp)]; omega
        · intro ev hev; exact hl ev (List.mem_cons_of_mem _ hev)
    change (evs.map fun ev => (e.state.sp - ev.low).toNat).foldl max 0 ≤ 0
    exact hFold _ 0 (by decide) hStk
  · show evs.length ≤ stepBound m a
    unfold stepBound; omega

theorem publicTrace : spec.PublicTrace machine := by
  rintro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hEnt₁ hEnt₂ ⟨⟨hFix₁, hAdm₁⟩, hVM₁⟩ ⟨⟨hFix₂, hAdm₂⟩, hVM₂⟩
    hSame _hAgree ⟨ev₁, hW₁, hP₁⟩ ⟨ev₂, hW₂, hP₂⟩
  change Env at e₁ e₂
  obtain ⟨evs₁, fn₁, hw₁, hl₁, _, _, _, _, _, _, hrds₁, hwrs₁, hcls₁⟩ :=
    exec_summary e₁ m₁ a hEnt₁ hFix₁ hVM₁ hAdm₁
  obtain ⟨evs₂, fn₂, hw₂, hl₂, _, _, _, _, _, _, hrds₂, hwrs₂, hcls₂⟩ :=
    exec_summary e₂ m₂ a hEnt₂ hFix₂ hVM₂ hAdm₂
  obtain ⟨rfl, rfl⟩ := DWalk.unique hw₁ hW₁
  obtain ⟨rfl, rfl⟩ := DWalk.unique hw₂ hW₂
  subst hP₁; subst hP₂
  obtain ⟨hBase, hText, _, hStackB, _, hSp, _⟩ := hSame
  have hFilterEq : (l : List Lantern.Reference.Address) →
      l.filter (fun p => !decide (stack e₁ p) && !decide (image e₁ p)) =
      l.filter (fun p => !decide (stack e₂ p) && !decide (image e₂ p)) := by
    intro l
    apply List.filter_congr
    intro p _
    have hs : decide (stack e₁ p) = decide (stack e₂ p) := by
      have hiff : stack e₁ p ↔ stack e₂ p := by simp [stack, hSp, hStackB]
      cases h1 : decide (stack e₁ p) <;> cases h2 : decide (stack e₂ p)
      · rfl
      · exact absurd (hiff.mpr (of_decide_eq_true h2)) (of_decide_eq_false h1)
      · exact absurd (hiff.mp (of_decide_eq_true h1)) (of_decide_eq_false h2)
      · rfl
    have hi : decide (image e₁ p) = decide (image e₂ p) := by
      have hiff : image e₁ p ↔ image e₂ p := by simp [image, hBase, hText]
      cases h1 : decide (image e₁ p) <;> cases h2 : decide (image e₂ p)
      · rfl
      · exact absurd (hiff.mpr (of_decide_eq_true h2)) (of_decide_eq_false h1)
      · exact absurd (hiff.mp (of_decide_eq_true h1)) (of_decide_eq_false h2)
      · rfl
    rw [hs, hi]
  rw [hrds₁, hrds₂, hwrs₁, hwrs₂, hcls₁, hcls₂]
  refine ⟨hFilterEq _, hFilterEq _, rfl, rfl, ?_⟩
  show (project e₁ fn₁ evs₁).steps = (project e₂ fn₂ evs₂).steps
  simp [project, hl₁, hl₂]

section Witness

private def wBase : BitVec 64 := 0x400000#64
private def wSp : BitVec 64 := 0x500000#64
private def wLr : BitVec 64 := 0x600000#64
private def wProg : Arm64.Program := Arm64.Program.ofWords wBase words0.toList

private def wMem : Arm64.Memory :=
  ⟨fun p =>
    if (p - wBase).toNat < 44 then
      some (some Perm.rx, wProg.code[(p - wBase).toNat]!)
    else if (0x100000 ≤ p.toNat ∧ p.toNat < 0x100080) ∨
        (0x200000 ≤ p.toNat ∧ p.toNat < 0x200008) then
      some (some Perm.rw, 0#8)
    else none⟩

private def wState : Arm64.State :=
  { regs := ⟨fun i =>
      if i = 0#5 then 0x100000#64
      else if i = 1#5 then 0x200000#64
      else if i = 30#5 then wLr
      else 0#64⟩
    sp := wSp
    pc := wBase
    mem := wMem
    status := .Running }

private def wEnv : Env :=
  { state := wState
    prog := wProg
    base := wBase
    textBytes := 44
    calleeName := fun _ => ""
    mkEvent := mkEvent
    stackBytes := 0
    entryOffset := 0 }

private def wArgs : Args := ⟨.mainnet, .phase0, 0x100000, 0x200000⟩
private def wRefMem : Lantern.Reference.Memory := fun p => wMem.read8 p

private def wVar : Variant :=
  ⟨none, .mainnet, some .phase0, 0⟩

private theorem wVar_mem : wVar ∈ variants := by decide

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  refine ⟨wEnv, wRefMem, wArgs, ?_, ⟨⟨⟨wVar, wVar_mem, rfl, rfl, rfl, rfl⟩, ?_⟩,
    ⟨wVar, wVar_mem, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩⟩
  · refine ⟨by decide, by simp [Fits, wArgs], by decide, by simp [Fits, wArgs], ?_⟩
    simp only [Apart, wArgs]; omega
  · refine ⟨?_, by decide, rfl, rfl, fun _ => rfl, by decide, ?_, ?_, by decide, rfl,
      by decide, ?_, ?_, ?_, ?_, ?_⟩
    · unfold Arm64.Program.CodeLoaded
      change wBase.toNat % 4 = 0 ∧ wBase.toNat + wProg.code.length ≤ 2 ^ 64 ∧
        ∀ (i : Nat) (hi : i < wProg.code.length),
          wMem.read8 (wBase + BitVec.ofNat 64 i) = wProg.code[i] ∧
            wMem.perm (wBase + BitVec.ofNat 64 i) = some Perm.rx ∧
              wMem.isLazyFree (wBase + BitVec.ofNat 64 i) = false
      have hLen : wProg.code.length = 44 := by
        rw [wProg, ofWords_code_length, Array.length_toList]; decide
      refine ⟨by decide, by rw [hLen]; decide, fun i hi => ?_⟩
      have hi44 : i < 44 := by rw [hLen] at hi; exact hi
      have hSub : (wBase + BitVec.ofNat 64 i) - wBase = BitVec.ofNat 64 i := by
        rw [BitVec.add_comm, BitVec.add_sub_cancel]
      have hMod : (BitVec.ofNat 64 i).toNat = i := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      simp only [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, wMem, hSub, hMod,
        hi44, ite_true]
      exact ⟨by simp [hi], rfl, rfl⟩
    · intro i hi
      match i with
      | 0 => rfl
      | 1 => rfl
      | _ + 2 => change _ < 2 at hi; omega
    · intro x hx
      simp only [argsList, wArgs, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> omega
    · intro p hp
      simp only [stack, wEnv, wState, wSp] at hp
      omega
    · intro p hp hw
      simp only [spec, writable, Within, wArgs] at hp
      simp only [image, Within, wEnv] at hw
      have hb : wBase.toNat = 0x400000 := by decide
      rw [hb] at hw
      omega
    · intro p hp
      simp only [stack, wEnv, wState, wSp] at hp
      omega
    · intro p hp
      have hRange : 0x100000 ≤ p.toNat ∧ p.toNat < 0x100080 := by
        simp only [spec, readable, Within, wArgs] at hp; omega
      have hNotCode : ¬((p - wBase).toNat < 44) := by
        intro hc
        have hb : wBase.toNat = 0x400000 := by decide
        have hSub : (p - wBase).toNat = 2 ^ 64 + p.toNat - wBase.toNat := by
          rw [BitVec.toNat_sub]; omega
        rw [hb] at hSub; omega
      have hIf : (0x100000 ≤ p.toNat ∧ p.toNat < 0x100080) ∨
          (0x200000 ≤ p.toNat ∧ p.toNat < 0x200008) := by omega
      have hMemRw : wMem.perm p = some Perm.rw ∧ wMem.isLazyFree p = false := by
        simp only [Arm64.Memory.perm, Arm64.Memory.isLazyFree, wMem, hNotCode, ite_false,
          hIf, ite_true]
        exact ⟨rfl, rfl⟩
      simp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
        wEnv, wState, hMemRw.1, hMemRw.2]
      rfl
    · intro p hp
      have hRange : 0x200000 ≤ p.toNat ∧ p.toNat < 0x200008 := by
        simp only [spec, writable, Within, wArgs] at hp; omega
      have hNotCode : ¬((p - wBase).toNat < 44) := by
        intro hc
        have hb : wBase.toNat = 0x400000 := by decide
        have hSub : (p - wBase).toNat = 2 ^ 64 + p.toNat - wBase.toNat := by
          rw [BitVec.toNat_sub]; omega
        rw [hb] at hSub; omega
      have hIf : (0x100000 ≤ p.toNat ∧ p.toNat < 0x100080) ∨
          (0x200000 ≤ p.toNat ∧ p.toNat < 0x200008) := by omega
      have hMemRw : wMem.perm p = some Perm.rw ∧ wMem.isLazyFree p = false := by
        simp only [Arm64.Memory.perm, Arm64.Memory.isLazyFree, wMem, hNotCode, ite_false,
          hIf, ite_true]
        exact ⟨rfl, rfl⟩
      simp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm,
        Arm64.Memory.allNoLazyFree, wEnv, wState, hMemRw.1, hMemRw.2]
      exact ⟨rfl, rfl⟩

end Witness

end Lantern.Proofs.ARM64.lantern_is_eligible_for_activation_queue

namespace Lantern.ARM64.lantern_is_eligible_for_activation_queue

abbrev machine : Lantern.Contract.Machine Lantern.Reference.IsEligibleForActivationQueue.Args :=
  Lantern.Proofs.ARM64.lantern_is_eligible_for_activation_queue.machine

abbrev stepBound : Lantern.Reference.Memory → Lantern.Reference.IsEligibleForActivationQueue.Args → Nat :=
  Lantern.Proofs.ARM64.lantern_is_eligible_for_activation_queue.stepBound

theorem equal :
    Lantern.Reference.IsEligibleForActivationQueue.spec.Equal .arm64 stepBound machine :=
  Lantern.Proofs.ARM64.lantern_is_eligible_for_activation_queue.equal

theorem publicTrace :
    Lantern.Reference.IsEligibleForActivationQueue.spec.PublicTrace machine :=
  Lantern.Proofs.ARM64.lantern_is_eligible_for_activation_queue.publicTrace

theorem nonVacuity :
    ∃ e m a, Lantern.Reference.IsEligibleForActivationQueue.spec.entry m a ∧
      machine.admissible e m a :=
  Lantern.Proofs.ARM64.lantern_is_eligible_for_activation_queue.nonVacuity

end Lantern.ARM64.lantern_is_eligible_for_activation_queue
