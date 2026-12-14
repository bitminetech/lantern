import LanternReference.IsEligibleForActivation
import LanternModels.ARM64
import LanternModels.ARM64.lantern_is_eligible_for_activationImage
import LanternProofs.ARM64.Contract
import LanternProofs.ARM64.Helpers

/-!
Full equivalence, public-trace non-interference, and non-vacuity proofs for
`lantern_is_eligible_for_activation` on ARM64 (`Armv8.0-A`, AAPCS64) across both
`mainnet` and `minimal` presets and all 8 forks (`phase0`..`gloas`).

Covers all 7 `ARCHITECTURE.md` §8 guarantee groups against
`Lantern.Reference.IsEligibleForActivation.spec` (`EthLib.Consensus.isEligibleForActivation`).
-/
namespace Lantern.ARM64.lantern_is_eligible_for_activation

open Arm64
open Lantern.Models
open Lantern.Reference
open Lantern.Reference.IsEligibleForActivation
open Lantern.Models.ARM64
open Lantern.Models.ARM64.lantern_is_eligible_for_activation
open Lantern.Proofs.ARM64.Contract
open Lantern.Proofs.ARM64.Helpers

def stepBound : Lantern.Reference.Memory → Args → Nat := fun _ _ => 11

def presetWords : Preset → Array (BitVec 32)
  | .mainnet => words0
  | .minimal => words1

def presetTextBytes : Preset → Nat
  | .mainnet => 44
  | .minimal => 36

def tailStart : Preset → Nat
  | .mainnet => 3
  | .minimal => 1

def mkEvent (inst : Arm64.Instr) (s : Arm64.State) : Event :=
  { pc := s.pc
    low := s.sp
    accesses := dataAccesses inst s
    target := match inst with
      | .bl offset => some (s.pc + offset)
      | .blr rn => some (s.readReg64 rn)
      | _ => none }

def HasImage (e : Env) (p : Preset) : Prop :=
  e.textBytes = presetTextBytes p ∧
  e.entryOffset = 0 ∧
  e.prog = Arm64.Program.ofWords e.base (presetWords p).toList ∧
  e.mkEvent = mkEvent

def machine : Lantern.Contract.Machine Args :=
  let base := Lantern.Proofs.ARM64.Contract.machine spec argsList (fun _ => True)
  { base with
    admissible := fun e m a =>
      HasImage e a.preset ∧
      Admissible (argsList a) (spec.stackBound .arm64 m a)
        (spec.readable m a) (spec.writable m a) e m }

private def wm0 : BitVec 32 := 0xd2803810#32
private def wm1 : BitVec 32 := 0xf2a00530#32
private def wm2 : BitVec 32 := 0xf8706803#32
private def wn0 : BitVec 32 := 0xf94de003#32

private def wt0 : BitVec 32 := 0xf9403024#32
private def wt1 : BitVec 32 := 0xf9403425#32
private def wt2 : BitVec 32 := 0xeb03009f#32
private def wt3 : BitVec 32 := 0xba4198a0#32
private def wt4 : BitVec 32 := 0x9a9f17e6#32
private def wt5 : BitVec 32 := 0xf9000046#32
private def wt6 : BitVec 32 := 0xd2800000#32
private def wt7 : BitVec 32 := 0xd65f03c0#32

private def im0 : Arm64.Instr :=
  .moveWide .W64 .MOVZ (.gpr 16#5) 0x1c0#16 0
private def im1 : Arm64.Instr :=
  .moveWide .W64 .MOVK (.gpr 16#5) 0x29#16 16
private def im2 : Arm64.Instr :=
  .ldr .W64 .X64 false (.gpr 3#5) (.RegOffset (.gpr 0#5) (.gpr 16#5) .UXTX 0)
private def in0 : Arm64.Instr :=
  .ldr .W64 .X64 false (.gpr 3#5) (.Offset (.gpr 0#5) 0x1bc0#64)

private def it0 : Arm64.Instr :=
  .ldr .W64 .X64 false (.gpr 4#5) (.Offset (.gpr 1#5) 96#64)
private def it1 : Arm64.Instr :=
  .ldr .W64 .X64 false (.gpr 5#5) (.Offset (.gpr 1#5) 104#64)
private def it2 : Arm64.Instr :=
  .addSubShift .W64 .SUBS .xzr (.gpr 4#5) (.gpr 3#5) .LSL 0
private def it3 : Arm64.Instr :=
  .condCompareImm .W64 false (.gpr 5#5) 1#5 0#4 .LS
private def it4 : Arm64.Instr :=
  .condSelect .W64 .CSINC (.gpr 6#5) .xzr .xzr .NE
private def it5 : Arm64.Instr :=
  .str .X64 (.gpr 6#5) (.Offset (.gpr 2#5) 0#64)
private def it6 : Arm64.Instr :=
  .moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0
private def it7 : Arm64.Instr :=
  .ret (.gpr 30#5)

private theorem decm0 : decode wm0 = some im0 := by decide
private theorem decm1 : decode wm1 = some im1 := by decide
private theorem decm2 : decode wm2 = some im2 := by decide
private theorem decn0 : decode wn0 = some in0 := by decide
private theorem dect0 : decode wt0 = some it0 := by decide
private theorem dect1 : decode wt1 = some it1 := by decide
private theorem dect2 : decode wt2 = some it2 := by decide
private theorem dect3 : decode wt3 = some it3 := by decide
private theorem dect4 : decode wt4 = some it4 := by decide
private theorem dect5 : decode wt5 = some it5 := by decide
private theorem dect6 : decode wt6 = some it6 := by decide
private theorem dect7 : decode wt7 = some it7 := by decide

private theorem presetWords_size (p : Preset) :
    (presetWords p).size = tailStart p + 8 := by
  cases p <;> decide

private theorem presetWords_tail (p : Preset) (k : Nat) (hk : k < 8) :
    (presetWords p)[tailStart p + k]'(by rw [presetWords_size]; omega) =
      match k with
      | 0 => wt0 | 1 => wt1 | 2 => wt2 | 3 => wt3
      | 4 => wt4 | 5 => wt5 | 6 => wt6 | _ => wt7 := by
  cases p <;> match k with
  | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl
  | 4 => rfl | 5 => rfl | 6 => rfl | 7 => rfl
  | n + 8 => omega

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

private theorem addr_within_sub {base off j len : Nat} (hFits : base + len ≤ 2 ^ 64)
    (hOff : off + 8 ≤ len) (hj : j < 8) :
    Within base len (addr (base + off) + BitVec.ofNat 64 j) := by
  have hEq : addr (base + off) + BitVec.ofNat 64 j = addr (base + off + j) := by
    apply BitVec.eq_of_toNat_eq
    simp [addr, BitVec.toNat_add, Nat.mod_add_mod, Nat.add_assoc]
  rw [hEq]
  simp only [Within, addr, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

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
  have hAddr : ∀ j : Nat, addr a + BitVec.ofNat 64 j = addr (a + j) := fun j => by
    apply BitVec.eq_of_toNat_eq
    simp [addr, BitVec.toNat_add, Nat.mod_add_mod]
  have hb : ∀ j : Nat, (mem.read8 (addr a + BitVec.ofNat 64 j)).toNat = (byteAt m (a + j)).toNat :=
    fun j => by rw [hAddr j, hm, byteAt, UInt8.toNat_toBitVec]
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

private theorem perm_write64 (m : Arm64.Memory) (a p : BitVec 64) (v : BitVec 64) :
    (m.write64 a v).perm p = m.perm p := by
  simp only [Arm64.Memory.write64, perm_write8]

private theorem isLazyFree_write8_false (m : Arm64.Memory) (a p : BitVec 64) (v : BitVec 8)
    (h : m.isLazyFree p = false) :
    (m.write8 a v).isLazyFree p = false := by
  by_cases hpa : p = a
  · subst hpa
    simp only [Arm64.Memory.isLazyFree, Arm64.Memory.write8, Arm64.Memory.rawPerm, ite_true]
    cases hc : m.cells p with
    | none => rfl
    | some cell =>
      rcases cell with ⟨op, _⟩
      cases op <;> rfl
  · simpa [Arm64.Memory.isLazyFree, Arm64.Memory.write8, hpa] using h

private theorem isLazyFree_write64_false (m : Arm64.Memory) (a p : BitVec 64) (v : BitVec 64)
    (h : m.isLazyFree p = false) :
    (m.write64 a v).isLazyFree p = false := by
  simp only [Arm64.Memory.write64]
  exact isLazyFree_write8_false _ _ _ _ (isLazyFree_write8_false _ _ _ _
    (isLazyFree_write8_false _ _ _ _ (isLazyFree_write8_false _ _ _ _
      (isLazyFree_write8_false _ _ _ _ (isLazyFree_write8_false _ _ _ _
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
  have hAddr : ∀ k : Nat, addr base + BitVec.ofNat 64 k = addr (base + k) := fun k => by
    apply BitVec.eq_of_toNat_eq
    simp [addr, BitVec.toNat_add, Nat.mod_add_mod]
  have hInj : ∀ k < 8, k ≠ j → addr (base + j) ≠ addr base + BitVec.ofNat 64 k := by
    intro k hk hne heq
    rw [hAddr k] at heq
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
      show addr (base + 1) = addr base + 1#64 by exact (hAddr 1).symm, read8_write8_eq]
  · rw [read8_write8_ne _ _ (hInj 7 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 6 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 5 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 4 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 3 (by omega) (by omega)),
      show addr (base + 2) = addr base + 2#64 by exact (hAddr 2).symm, read8_write8_eq]
  · rw [read8_write8_ne _ _ (hInj 7 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 6 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 5 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 4 (by omega) (by omega)),
      show addr (base + 3) = addr base + 3#64 by exact (hAddr 3).symm, read8_write8_eq]
  · rw [read8_write8_ne _ _ (hInj 7 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 6 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 5 (by omega) (by omega)),
      show addr (base + 4) = addr base + 4#64 by exact (hAddr 4).symm, read8_write8_eq]
  · rw [read8_write8_ne _ _ (hInj 7 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 6 (by omega) (by omega)),
      show addr (base + 5) = addr base + 5#64 by exact (hAddr 5).symm, read8_write8_eq]
  · rw [read8_write8_ne _ _ (hInj 7 (by omega) (by omega)),
      show addr (base + 6) = addr base + 6#64 by exact (hAddr 6).symm, read8_write8_eq]
  · rw [show addr (base + 7) = addr base + 7#64 by exact (hAddr 7).symm, read8_write8_eq]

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
  by_cases hle : y.toNat ≤ x.toNat <;> simp [hle] <;> omega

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

private theorem condHolds_ls_sub (x y : BitVec 64) :
    ConditionHolds .LS (AddWithCarry64 x (~~~y) true).2 = decide (x.toNat ≤ y.toNat) := by
  simp only [ConditionHolds, addWithCarry64_sub_c, addWithCarry64_sub_z]
  by_cases hle : x.toNat ≤ y.toNat
  · by_cases heq : x.toNat = y.toNat
    · simp [heq]
    · have hny : ¬(y.toNat ≤ x.toNat) := by omega
      simp [hle, heq, hny]
  · have hyx : y.toNat ≤ x.toNat := by omega
    have hne : x.toNat ≠ y.toNat := by omega
    simp [hle, hyx, hne]

private theorem addWithCarry64_add1_z (x : BitVec 64) :
    (AddWithCarry64 x 1#64 false).2.z = decide (x.toNat = 2 ^ 64 - 1) := by
  simp only [AddWithCarry64]
  have hx : x.toNat < 2 ^ 64 := x.isLt
  have hSum : (x.zeroExtend 65 + 1#65).truncate 64 == 0#64 ↔ x.toNat = 2 ^ 64 - 1 := by
    simp only [beq_iff_eq]
    constructor
    · intro h
      have ht := congrArg BitVec.toNat h
      simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.zeroExtend,
        BitVec.toNat_ofNat] at ht
      rw [Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 65),
        Nat.mod_eq_of_lt (by omega : 1 < 2 ^ 65),
        Nat.mod_eq_of_lt (by omega : x.toNat + 1 < 2 ^ 65)] at ht
      change (x.toNat + 1) % 2 ^ 64 = 0 at ht
      omega
    · intro h
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.zeroExtend,
        BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 65),
        Nat.mod_eq_of_lt (by omega : 1 < 2 ^ 65),
        Nat.mod_eq_of_lt (by omega : x.toNat + 1 < 2 ^ 65), h]
  have hSum' : (1#65 + x.zeroExtend 65).truncate 64 == 0#64 ↔ x.toNat = 2 ^ 64 - 1 := by
    rw [BitVec.add_comm]; exact hSum
  exact Bool.eq_iff_iff.mpr (by simpa [decide_eq_true_eq] using hSum')

private theorem regFile_read_write_ne (rf : RegFile) {i j : BitVec 5} (v : BitVec 64) (h : i ≠ j) :
    (rf.write j v).read i = rf.read i := by
  simp [RegFile.read, RegFile.write, h]

private theorem regFile_read_write_same (rf : RegFile) (i : BitVec 5) (v : BitVec 64) :
    (rf.write i v).read i = v := by
  simp [RegFile.read, RegFile.write]

private theorem dwalk_last_eq (prog : Arm64.Program) (mkEv : Arm64.Instr → Arm64.State → Event)
    {s s' : Arm64.State} {i : Arm64.Instr}
    (hrun : s.status = .Running)
    (hfetch : prog.fetchMem s.mem s.pc = some i)
    (hret : isReturn i = true)
    (halive : (prog.evalInst i s).status = .Running)
    (hs' : s' = prog.evalInst i s) :
    DWalk prog mkEv 0 s s' [mkEv i s] := by
  subst hs'
  exact DWalk.last hrun hfetch hret halive

private theorem dataBytes_append (e : Env) (w : Bool) (xs ys : List Event) :
    dataBytes e w (xs ++ ys) = dataBytes e w xs ++ dataBytes e w ys := by
  simp [dataBytes, List.flatMap_append, List.filter_append]

private theorem calls_append (e : Env) (xs ys : List Event) :
    calls e (xs ++ ys) = calls e xs ++ calls e ys := by
  simp [calls, List.filterMap_append]

private def tailWordsAddrList (a : Args) : List Lantern.Reference.Address :=
  ([addr (a.validator + 96), addr (a.validator + 104)].flatMap
    fun base => (List.range 8).map fun j => base + BitVec.ofNat 64 j)

private def allReadAddrs (a : Args) : List Lantern.Reference.Address :=
  ((List.range 8).map fun j => addr (a.state + finalizedEpochOffset a.preset) + BitVec.ofNat 64 j) ++
    tailWordsAddrList a

private theorem tail_exec (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hEnt : entry m a) (hImg : HasImage e a.preset)
    (hAdm : Admissible (argsList a) (spec.stackBound .arm64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (sMid : Arm64.State)
    (hMidRun : sMid.status = .Running)
    (hMidPc : sMid.pc = e.base + BitVec.ofNat 64 (4 * tailStart a.preset))
    (hMidSp : sMid.sp = e.state.sp)
    (hMidMem : sMid.mem = e.state.mem)
    (hMidX3 : sMid.readReg64 (.gpr 3#5) = e.state.mem.read64 (addr (a.state + finalizedEpochOffset a.preset)))
    (hMidX1 : sMid.readReg64 (.gpr 1#5) = addr a.validator)
    (hMidX2 : sMid.readReg64 (.gpr 2#5) = addr a.out)
    (hMidOther : ∀ r : BitVec 5, r ≠ 3#5 → r ≠ 16#5 → r ≠ 31#5 →
      sMid.readReg64 (.gpr r) = e.state.readReg64 (.gpr r)) :
    ∃ evs f,
      DWalk e.prog e.mkEvent 0 sMid f evs ∧
      evs.length = 8 ∧
      f.readReg64 (argReg 0) = BitVec.ofNat 64 Status.OK ∧
      Returned e f ∧
      (∀ p, ¬spec.writable m a p → f.mem.read8 p = m p) ∧
      HoldsU64 f.mem.read8 a.out (if eligibleBool m a then 1 else 0) ∧
      (∀ ev ∈ evs, (e.state.sp - ev.low).toNat = 0) ∧
      (∀ ev ∈ evs, ∀ acc ∈ ev.accesses, ∀ p ∈ acc.addresses,
        stack e p ∨ (if acc.write then spec.writable m a p else spec.readable m a p)) ∧
      dataBytes e false evs = (tailWordsAddrList a).filter
        (fun p => !(decide (stack e p)) && !(decide (image e p))) ∧
      dataBytes e true evs = ((List.range 8).map fun j => addr a.out + BitVec.ofNat 64 j).filter
        (fun p => !(decide (stack e p)) && !(decide (image e p))) ∧
      calls e evs = [] := by
  obtain ⟨_, _hSFits, _, hVFits, _, hOFits, _, _⟩ := hEnt
  obtain ⟨hText, _hOff, hProg, hMkEv⟩ := hImg
  have hLoaded : (Arm64.Program.ofWords e.base (presetWords a.preset).toList).CodeLoaded e.state.mem := by
    rw [← hProg]; exact hAdm.loaded
  have hVal96Read : ∀ j < 8, spec.readable m a (addr (a.validator + 96) + BitVec.ofNat 64 j) := fun j hj =>
    Or.inr (addr_within_sub hVFits (off := 96) (by omega) hj)
  have hVal104Read : ∀ j < 8, spec.readable m a (addr (a.validator + 104) + BitVec.ofNat 64 j) := fun j hj =>
    Or.inr (addr_within_sub hVFits (off := 104) (by omega) hj)
  have hOutWrite : ∀ j < 8, spec.writable m a (addr a.out + BitVec.ofNat 64 j) := fun j hj => by
    show Within a.out 8 (addr a.out + BitVec.ofNat 64 j)
    simpa using addr_within_sub hOFits (off := 0) (by omega) hj
  have hCanR_96 : e.state.mem.canRead (addr (a.validator + 96)) 8 = true :=
    canRead8_of_canRead1 e.state.mem (addr (a.validator + 96)) fun j hj => hAdm.readPerm _ (hVal96Read j hj)
  have hCanR_104 : e.state.mem.canRead (addr (a.validator + 104)) 8 = true :=
    canRead8_of_canRead1 e.state.mem (addr (a.validator + 104)) fun j hj => hAdm.readPerm _ (hVal104Read j hj)
  have hCanW_out : e.state.mem.canWrite (addr a.out) 8 = true :=
    canWrite8_of_canWrite1 e.state.mem (addr a.out) fun j hj => (hAdm.writePerm _ (hOutWrite j hj)).2
  have h96 : addr a.validator + 96#64 = addr (a.validator + 96) := by
    apply BitVec.eq_of_toNat_eq; simp [addr, BitVec.toNat_add, Nat.mod_add_mod]
  have h104 : addr a.validator + 104#64 = addr (a.validator + 104) := by
    apply BitVec.eq_of_toNat_eq; simp [addr, BitVec.toNat_add, Nat.mod_add_mod]
  let finVal := e.state.mem.read64 (addr (a.state + finalizedEpochOffset a.preset))
  let eligVal := e.state.mem.read64 (addr (a.validator + 96))
  let actVal := e.state.mem.read64 (addr (a.validator + 104))

  have fetchTail : ∀ (k : Nat) (hk : k < 8) (mem : Arm64.Memory)
      (hL : (Arm64.Program.ofWords e.base (presetWords a.preset).toList).CodeLoaded mem)
      (w : BitVec 32) (inst : Arm64.Instr),
      (presetWords a.preset)[tailStart a.preset + k]'(by rw [presetWords_size]; omega) = w →
      decode w = some inst →
      e.prog.fetchMem mem (e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + k))) = some inst := by
    intro k hk mem hL w inst hw hdec
    rw [hProg]
    have hft := fetch_word_at e.base (presetWords a.preset) mem hL
      ⟨tailStart a.preset + k, by rw [presetWords_size]; omega⟩
    dsimp only at hft
    rw [hft, hw, hdec]

  -- Tail step 0: ldr x4, [x1, #96]
  have f0 : e.prog.fetchMem sMid.mem sMid.pc = some it0 := by
    rw [hMidMem, hMidPc]
    exact fetchTail 0 (by omega) e.state.mem hLoaded wt0 it0 (presetWords_tail a.preset 0 (by omega)) dect0
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = e.prog.evalInst it0 sMid := ⟨_, rfl⟩
  have s1_eq : s1 = { sMid with
      regs := sMid.regs.write 4#5 eligVal,
      pc := e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 1)) } := by
    rw [hs1]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    simp only [it0, execLdr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode,
      hMidX1, h96, MemWidth.bytes, hMidMem, hCanR_96, Bool.not_true, Bool.false_eq_true, ite_false,
      Arm64.Memory.readSized, Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC,
      hMidPc]
    congr 1; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; rfl

  -- Tail step 1: ldr x5, [x1, #104]
  have f1 : e.prog.fetchMem s1.mem s1.pc = some it1 := by
    rw [show s1.mem = e.state.mem by rw [s1_eq, hMidMem],
      show s1.pc = e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 1)) by rw [s1_eq]]
    exact fetchTail 1 (by omega) e.state.mem hLoaded wt1 it1 (presetWords_tail a.preset 1 (by omega)) dect1
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = e.prog.evalInst it1 s1 := ⟨_, rfl⟩
  have s1_x1 : s1.readReg64 (.gpr 1#5) = addr a.validator := by
    rw [s1_eq, Arm64.State.readReg64]
    simp only [beq_iff_eq, show (1#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    rw [regFile_read_write_ne _ _ (by decide : (1#5 : BitVec 5) ≠ 4#5)]
    exact hMidX1
  have s2_eq : s2 = { s1 with
      regs := s1.regs.write 5#5 actVal,
      pc := e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 2)) } := by
    rw [hs2]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    simp only [it1, execLdr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode,
      s1_x1, h104, MemWidth.bytes, show s1.mem = e.state.mem by rw [s1_eq, hMidMem], hCanR_104,
      Bool.not_true, Bool.false_eq_true, ite_false, Arm64.Memory.readSized, Arm64.State.writeReg,
      Arm64.State.writeReg64, Arm64.State.advancePC,
      show s1.pc = e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 1)) by rw [s1_eq]]
    congr 1; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; rfl

  -- Tail step 2: cmp x4, x3
  have f2 : e.prog.fetchMem s2.mem s2.pc = some it2 := by
    rw [show s2.mem = e.state.mem by rw [s2_eq, s1_eq, hMidMem],
      show s2.pc = e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 2)) by rw [s2_eq]]
    exact fetchTail 2 (by omega) e.state.mem hLoaded wt2 it2 (presetWords_tail a.preset 2 (by omega)) dect2
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = e.prog.evalInst it2 s2 := ⟨_, rfl⟩
  have s2_x4 : s2.readReg64 (.gpr 4#5) = eligVal := by
    rw [s2_eq, Arm64.State.readReg64]
    simp only [beq_iff_eq, show (4#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    rw [regFile_read_write_ne _ _ (by decide : (4#5 : BitVec 5) ≠ 5#5), s1_eq, regFile_read_write_same]
  have s2_x3 : s2.readReg64 (.gpr 3#5) = finVal := by
    rw [s2_eq, Arm64.State.readReg64]
    simp only [beq_iff_eq, show (3#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    rw [regFile_read_write_ne _ _ (by decide : (3#5 : BitVec 5) ≠ 5#5), s1_eq,
      regFile_read_write_ne _ _ (by decide : (3#5 : BitVec 5) ≠ 4#5)]
    exact hMidX3
  have s3_eq : s3 = { s2 with
      pstate := (AddWithCarry64 eligVal (~~~finVal) true).2,
      pc := e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 3)) } := by
    rw [hs3]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    simp only [it2, execAddSubShift, Arm64.State.readReg, s2_x4, s2_x3, shiftVal, shift64,
      Nat.mod_eq_of_lt (by decide : 0 < 64), BitVec.shiftLeft_zero, evalAddSub, ite_true,
      Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.setPState, Arm64.State.advancePC,
      show s2.pc = e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 2)) by rw [s2_eq]]
    congr 1; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; rfl

  -- Tail step 3: ccmn x5, #1, #0, ls
  have f3 : e.prog.fetchMem s3.mem s3.pc = some it3 := by
    rw [show s3.mem = e.state.mem by rw [s3_eq, s2_eq, s1_eq, hMidMem],
      show s3.pc = e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 3)) by rw [s3_eq]]
    exact fetchTail 3 (by omega) e.state.mem hLoaded wt3 it3 (presetWords_tail a.preset 3 (by omega)) dect3
  obtain ⟨s4, hs4⟩ : ∃ s4, s4 = e.prog.evalInst it3 s3 := ⟨_, rfl⟩
  have s3_x5 : s3.readReg64 (.gpr 5#5) = actVal := by
    rw [s3_eq, s2_eq, Arm64.State.readReg64]
    simp only [beq_iff_eq, show (5#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    rw [regFile_read_write_same]
  let ps3 : PState :=
    if eligVal.toNat ≤ finVal.toNat then (AddWithCarry64 actVal 1#64 false).2
    else PState.ofBits4 0#4
  have s4_eq : s4 = { s3 with pstate := ps3, pc := e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 4)) } := by
    rw [hs4]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    have hCond : ConditionHolds .LS s3.pstate = decide (eligVal.toNat ≤ finVal.toNat) := by
      rw [s3_eq]; exact condHolds_ls_sub eligVal finVal
    have hImm : (1#5 : BitVec 5).zeroExtend 64 = 1#64 := by decide
    simp only [it3, execCondCompare, hCond, Arm64.State.readReg, s3_x5, hImm, evalAddSub,
      Bool.false_eq_true, ite_false, ite_true, Arm64.State.setPState, Arm64.State.advancePC,
      show s3.pc = e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 3)) by rw [s3_eq]]
    by_cases hle : eligVal.toNat ≤ finVal.toNat
    · simp only [ps3, hle, decide_true, ite_true]
      congr 1; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; rfl
    · simp only [ps3, hle, decide_false, Bool.false_eq_true, ite_false]
      congr 1; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; rfl

  -- Tail step 4: cset x6, eq (CSINC x6, xzr, xzr, NE)
  have f4 : e.prog.fetchMem s4.mem s4.pc = some it4 := by
    rw [show s4.mem = e.state.mem by rw [s4_eq, s3_eq, s2_eq, s1_eq, hMidMem],
      show s4.pc = e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 4)) by rw [s4_eq]]
    exact fetchTail 4 (by omega) e.state.mem hLoaded wt4 it4 (presetWords_tail a.preset 4 (by omega)) dect4
  obtain ⟨s5, hs5⟩ : ∃ s5, s5 = e.prog.evalInst it4 s4 := ⟨_, rfl⟩
  let resBit : BitVec 64 := if eligVal.toNat ≤ finVal.toNat ∧ actVal.toNat = 2 ^ 64 - 1 then 1#64 else 0#64
  have hPs3z : ps3.z = decide (eligVal.toNat ≤ finVal.toNat ∧ actVal.toNat = 2 ^ 64 - 1) := by
    simp only [ps3]
    by_cases hle : eligVal.toNat ≤ finVal.toNat
    · simp only [hle, ite_true, addWithCarry64_add1_z, true_and]
    · simp [hle, PState.ofBits4]
  have s5_eq : s5 = { s4 with
      regs := s4.regs.write 6#5 resBit,
      pc := e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 5)) } := by
    rw [hs5]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    simp only [it4, execCondSelect, ConditionHolds, show s4.pstate = ps3 by rw [s4_eq], hPs3z,
      Arm64.State.readReg, Arm64.State.readReg64, Arm64.State.writeReg, Arm64.State.writeReg64,
      Arm64.State.advancePC, show s4.pc = e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 4)) by rw [s4_eq]]
    by_cases hElig : eligVal.toNat ≤ finVal.toNat ∧ actVal.toNat = 2 ^ 64 - 1
    · simp only [resBit, hElig]
      congr 1; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; rfl
    · simp only [resBit, hElig]
      congr 1; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; rfl

  -- Tail step 5: str x6, [x2]
  have f5 : e.prog.fetchMem s5.mem s5.pc = some it5 := by
    rw [show s5.mem = e.state.mem by rw [s5_eq, s4_eq, s3_eq, s2_eq, s1_eq, hMidMem],
      show s5.pc = e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 5)) by rw [s5_eq]]
    exact fetchTail 5 (by omega) e.state.mem hLoaded wt5 it5 (presetWords_tail a.preset 5 (by omega)) dect5
  obtain ⟨s6, hs6⟩ : ∃ s6, s6 = e.prog.evalInst it5 s5 := ⟨_, rfl⟩
  have s5_x2 : s5.readReg64 (.gpr 2#5) = addr a.out := by
    rw [s5_eq, Arm64.State.readReg64]
    simp only [beq_iff_eq, show (2#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    rw [regFile_read_write_ne _ _ (by decide : (2#5 : BitVec 5) ≠ 6#5), s4_eq, s3_eq, s2_eq,
      regFile_read_write_ne _ _ (by decide : (2#5 : BitVec 5) ≠ 5#5), s1_eq,
      regFile_read_write_ne _ _ (by decide : (2#5 : BitVec 5) ≠ 4#5)]
    exact hMidX2
  have s5_x6 : s5.readReg64 (.gpr 6#5) = resBit := by
    rw [s5_eq, Arm64.State.readReg64]
    simp only [beq_iff_eq, show (6#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    rw [regFile_read_write_same]
  have s6_eq : s6 = { s5 with
      mem := e.state.mem.write64 (addr a.out) resBit,
      pc := e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 6)) } := by
    rw [hs6]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    simp only [it5, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode,
      s5_x2, s5_x6, show addr a.out + 0#64 = addr a.out by simp, MemWidth.bytes,
      show s5.mem = e.state.mem by rw [s5_eq, s4_eq, s3_eq, s2_eq, s1_eq, hMidMem],
      hCanW_out, Bool.not_true, Bool.false_eq_true, ite_false, Arm64.Memory.writeSized,
      Arm64.State.setMem, Arm64.State.advancePC,
      show s5.pc = e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 5)) by rw [s5_eq]]
    congr 1; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; rfl
  have hLoaded6 : (Arm64.Program.ofWords e.base (presetWords a.preset).toList).CodeLoaded s6.mem := by
    rw [Arm64.Program.CodeLoaded] at hLoaded ⊢
    rcases hLoaded with ⟨hAl, hFit, hBy⟩
    have hlen : (Arm64.Program.ofWords e.base (presetWords a.preset).toList).code.length =
        presetTextBytes a.preset := by
      rw [ofWords_code_length, Array.length_toList, presetWords_size]
      cases a.preset <;> decide
    have hBaseFit : e.base.toNat + presetTextBytes a.preset ≤ 2 ^ 64 := by
      rw [← hlen]; exact hFit
    refine ⟨hAl, hFit, fun i hi => ?_⟩
    have hiLen : i < presetTextBytes a.preset := hlen ▸ hi
    have hNotW : ¬Within a.out 8 (e.base + BitVec.ofNat 64 i) := by
      intro hw
      exact hAdm.dataApart (e.base + BitVec.ofNat 64 i) hw (by
        show Within e.base.toNat e.textBytes (e.base + BitVec.ofNat 64 i)
        rw [hText]
        have hi64 : i < 2 ^ 64 := by cases a.preset <;> simp [presetTextBytes] at hiLen <;> omega
        have hsum64 : e.base.toNat + i < 2 ^ 64 := by omega
        simp only [Within, BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hi64, Nat.mod_eq_of_lt hsum64]
        exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hiLen _⟩)
    rw [s6_eq]
    change (e.state.mem.write64 (addr a.out) resBit).read8 (e.base + BitVec.ofNat 64 i) = _ ∧
      (e.state.mem.write64 (addr a.out) resBit).perm (e.base + BitVec.ofNat 64 i) = _ ∧
      (e.state.mem.write64 (addr a.out) resBit).isLazyFree (e.base + BitVec.ofNat 64 i) = _
    exact ⟨by rw [read8_write64_outside _ _ hOFits _ _ hNotW]; exact (hBy i hi).1,
      by rw [perm_write64]; exact (hBy i hi).2.1,
      isLazyFree_write64_false _ _ _ _ (hBy i hi).2.2⟩

  -- Tail step 6: mov x0, #0
  have f6 : e.prog.fetchMem s6.mem s6.pc = some it6 := by
    rw [show s6.pc = e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 6)) by rw [s6_eq]]
    exact fetchTail 6 (by omega) s6.mem hLoaded6 wt6 it6 (presetWords_tail a.preset 6 (by omega)) dect6
  obtain ⟨s7, hs7⟩ : ∃ s7, s7 = e.prog.evalInst it6 s6 := ⟨_, rfl⟩
  have s7_eq : s7 = { s6 with
      regs := s6.regs.write 0#5 0#64,
      pc := e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 7)) } := by
    rw [hs7]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    simp only [it6, execMoveWide, Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC,
      show s6.pc = e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 6)) by rw [s6_eq]]
    congr 1; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; rfl

  -- Tail step 7: ret
  have f7 : e.prog.fetchMem s7.mem s7.pc = some it7 := by
    rw [show s7.pc = e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 7)) by rw [s7_eq],
      show s7.mem = s6.mem by rw [s7_eq]]
    exact fetchTail 7 (by omega) s6.mem hLoaded6 wt7 it7 (presetWords_tail a.preset 7 (by omega)) dect7
  obtain ⟨s8, hs8⟩ : ∃ s8, s8 = e.prog.evalInst it7 s7 := ⟨_, rfl⟩
  have hRegStep : ∀ (r : BitVec 5), r ≠ 0#5 → r ≠ 3#5 → r ≠ 4#5 → r ≠ 5#5 → r ≠ 6#5 → r ≠ 16#5 → r ≠ 31#5 →
      s7.readReg64 (.gpr r) = e.state.readReg64 (.gpr r) := by
    intro r h0 h3 h4 h5 h6 h16 h31
    have h1 : s1.readReg64 (.gpr r) = sMid.readReg64 (.gpr r) := by
      rw [s1_eq, Arm64.State.readReg64, Arm64.State.readReg64]
      simp only [beq_iff_eq, h31, ite_false]; exact regFile_read_write_ne _ _ h4
    have h2 : s2.readReg64 (.gpr r) = s1.readReg64 (.gpr r) := by
      rw [s2_eq, Arm64.State.readReg64, Arm64.State.readReg64]
      simp only [beq_iff_eq, h31, ite_false]; exact regFile_read_write_ne _ _ h5
    have h3s : s3.readReg64 (.gpr r) = s2.readReg64 (.gpr r) := by rw [s3_eq, Arm64.State.readReg64, Arm64.State.readReg64]
    have h4s : s4.readReg64 (.gpr r) = s3.readReg64 (.gpr r) := by rw [s4_eq, Arm64.State.readReg64, Arm64.State.readReg64]
    have h5s : s5.readReg64 (.gpr r) = s4.readReg64 (.gpr r) := by
      rw [s5_eq, Arm64.State.readReg64, Arm64.State.readReg64]
      simp only [beq_iff_eq, h31, ite_false]; exact regFile_read_write_ne _ _ h6
    have h6s : s6.readReg64 (.gpr r) = s5.readReg64 (.gpr r) := by rw [s6_eq, Arm64.State.readReg64, Arm64.State.readReg64]
    have h7s : s7.readReg64 (.gpr r) = s6.readReg64 (.gpr r) := by
      rw [s7_eq, Arm64.State.readReg64, Arm64.State.readReg64]
      simp only [beq_iff_eq, h31, ite_false]; exact regFile_read_write_ne _ _ h0
    exact h7s.trans (h6s.trans (h5s.trans (h4s.trans (h3s.trans (h2.trans (h1.trans (hMidOther r h3 h16 h31)))))))
  have s7_lr : s7.readReg64 (.gpr 30#5) = ret e := by
    rw [ret, show argReg 30 = Reg.gpr 30#5 from rfl]
    exact hRegStep 30#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have s8_eq : s8 = { s7 with pc := ret e } := by
    rw [hs8]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    simp only [it7, s7_lr, Arm64.State.setPC]

  have hSt1 : s1.status = .Running := by rw [s1_eq]; exact hMidRun
  have hSt2 : s2.status = .Running := by rw [s2_eq]; exact hSt1
  have hSt3 : s3.status = .Running := by rw [s3_eq]; exact hSt2
  have hSt4 : s4.status = .Running := by rw [s4_eq]; exact hSt3
  have hSt5 : s5.status = .Running := by rw [s5_eq]; exact hSt4
  have hSt6 : s6.status = .Running := by rw [s6_eq]; exact hSt5
  have hSt7 : s7.status = .Running := by rw [s7_eq]; exact hSt6
  have hSp1 : s1.sp = e.state.sp := by rw [s1_eq, hMidSp]
  have hSp2 : s2.sp = e.state.sp := by rw [s2_eq]; exact hSp1
  have hSp3 : s3.sp = e.state.sp := by rw [s3_eq]; exact hSp2
  have hSp4 : s4.sp = e.state.sp := by rw [s4_eq]; exact hSp3
  have hSp5 : s5.sp = e.state.sp := by rw [s5_eq]; exact hSp4
  have hSp6 : s6.sp = e.state.sp := by rw [s6_eq]; exact hSp5
  have hSp7 : s7.sp = e.state.sp := by rw [s7_eq]; exact hSp6

  let evs : List Event :=
    [mkEvent it0 sMid, mkEvent it1 s1, mkEvent it2 s2, mkEvent it3 s3,
     mkEvent it4 s4, mkEvent it5 s5, mkEvent it6 s6, mkEvent it7 s7]
  have hWalk : DWalk e.prog e.mkEvent 0 sMid s8 evs := by
    rw [hMkEv]
    refine dwalk_flat_step hMidRun f0 rfl rfl ?_; rw [← hs1]
    refine dwalk_flat_step hSt1 f1 rfl rfl ?_; rw [← hs2]
    refine dwalk_flat_step hSt2 f2 rfl rfl ?_; rw [← hs3]
    refine dwalk_flat_step hSt3 f3 rfl rfl ?_; rw [← hs4]
    refine dwalk_flat_step hSt4 f4 rfl rfl ?_; rw [← hs5]
    refine dwalk_flat_step hSt5 f5 rfl rfl ?_; rw [← hs6]
    refine dwalk_flat_step hSt6 f6 rfl rfl ?_; rw [← hs7]
    exact dwalk_last_eq e.prog mkEvent hSt7 f7 rfl (by rw [← hs8, s8_eq]; exact hSt7) hs8

  have hFinNat : finVal.toNat = u64At m (a.state + finalizedEpochOffset a.preset) :=
    read64_toNat_eq e.state.mem m hAdm.memory _
  have hEligNat : eligVal.toNat = u64At m (a.validator + 96) :=
    read64_toNat_eq e.state.mem m hAdm.memory _
  have hActNat : actVal.toNat = u64At m (a.validator + 104) :=
    read64_toNat_eq e.state.mem m hAdm.memory _
  have hResBit : resBit = if eligibleBool m a then 1#64 else 0#64 := by
    dsimp only [resBit]
    rw [eligibleBool_eq, hFinNat, hEligNat, hActNat]
    by_cases h : u64At m (a.validator + 96) ≤ u64At m (a.state + finalizedEpochOffset a.preset) ∧
        u64At m (a.validator + 104) = 2 ^ 64 - 1
    · simp [h]
    · simp [h]
  have hm8 : s8.mem = e.state.mem.write64 (addr a.out) (if eligibleBool m a then 1#64 else 0#64) := by
    rw [s8_eq, s7_eq, s6_eq, hResBit]

  refine ⟨evs, s8, hWalk, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [s8_eq, s7_eq, show argReg 0 = Reg.gpr 0#5 from rfl, Arm64.State.readReg64]
    simp only [beq_iff_eq, show (0#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    rw [regFile_read_write_same]; rfl
  · refine ⟨by rw [s8_eq], by rw [s8_eq, hSp7], ?_, ?_⟩
    · intro k hk1 hk2
      have hne0 : BitVec.ofNat 5 k ≠ 0#5 := by
        intro h; have := congrArg BitVec.toNat h
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
      have hne3 : BitVec.ofNat 5 k ≠ 3#5 := by
        intro h; have := congrArg BitVec.toNat h
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
      have hne4 : BitVec.ofNat 5 k ≠ 4#5 := by
        intro h; have := congrArg BitVec.toNat h
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
      have hne5 : BitVec.ofNat 5 k ≠ 5#5 := by
        intro h; have := congrArg BitVec.toNat h
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
      have hne6 : BitVec.ofNat 5 k ≠ 6#5 := by
        intro h; have := congrArg BitVec.toNat h
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
      have hne16 : BitVec.ofNat 5 k ≠ 16#5 := by
        intro h; have := congrArg BitVec.toNat h
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
      have hne31 : BitVec.ofNat 5 k ≠ 31#5 := by
        intro h; have := congrArg BitVec.toNat h
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
      rw [show s8.readReg64 (argReg k) = s7.readReg64 (.gpr (BitVec.ofNat 5 k)) by rw [s8_eq]; rfl]
      exact hRegStep _ hne0 hne3 hne4 hne5 hne6 hne16 hne31
    · rw [show s8.readReg64 (argReg 18) = s7.readReg64 (.gpr 18#5) by rw [s8_eq]; rfl]
      exact hRegStep 18#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro p hnw
    rw [hm8, read8_write64_outside _ _ hOFits _ _ hnw]
    exact hAdm.memory p
  · dsimp only [HoldsU64, u64At, readLE, Nat.add_zero, byteAt]
    rw [hm8]
    have hb0 : ∀ v : BitVec 64,
        (e.state.mem.write64 (addr a.out) v).read8 (addr a.out) = v.extractLsb' 0 8 :=
      fun v => by simpa using read8_write64_byte e.state.mem a.out hOFits v 0 (by omega)
    have h2 : a.out + 1 + 1 = a.out + 2 := by omega
    have h3 : a.out + 1 + 1 + 1 = a.out + 3 := by omega
    have h4 : a.out + 1 + 1 + 1 + 1 = a.out + 4 := by omega
    have h5 : a.out + 1 + 1 + 1 + 1 + 1 = a.out + 5 := by omega
    have h6 : a.out + 1 + 1 + 1 + 1 + 1 + 1 = a.out + 6 := by omega
    have h7 : a.out + 1 + 1 + 1 + 1 + 1 + 1 + 1 = a.out + 7 := by omega
    by_cases h : eligibleBool m a
    · simp only [h, ite_true]
      rw [h7, h6, h5, h4, h3, h2, hb0,
        read8_write64_byte _ _ hOFits _ 1 (by omega),
        read8_write64_byte _ _ hOFits _ 2 (by omega), read8_write64_byte _ _ hOFits _ 3 (by omega),
        read8_write64_byte _ _ hOFits _ 4 (by omega), read8_write64_byte _ _ hOFits _ 5 (by omega),
        read8_write64_byte _ _ hOFits _ 6 (by omega), read8_write64_byte _ _ hOFits _ 7 (by omega)]
      decide
    · simp only [h, Bool.false_eq_true, ite_false]
      rw [h7, h6, h5, h4, h3, h2, hb0,
        read8_write64_byte _ _ hOFits _ 1 (by omega),
        read8_write64_byte _ _ hOFits _ 2 (by omega), read8_write64_byte _ _ hOFits _ 3 (by omega),
        read8_write64_byte _ _ hOFits _ 4 (by omega), read8_write64_byte _ _ hOFits _ 5 (by omega),
        read8_write64_byte _ _ hOFits _ 6 (by omega), read8_write64_byte _ _ hOFits _ 7 (by omega)]
      decide
  · intro ev hev
    simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [mkEvent, hMidSp, hSp1, hSp2, hSp3, hSp4, hSp5, hSp6, hSp7,
        BitVec.sub_self, BitVec.toNat_zero]
  · intro ev hev acc hacc p hp
    simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [mkEvent, dataAccesses, evalAddrMode, it0, hMidX1, h96,
        MemWidth.bytes, List.mem_singleton] at hacc
      subst hacc; simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨j, hj, rfl⟩
      exact Or.inr (hVal96Read j hj)
    · simp only [mkEvent, dataAccesses, evalAddrMode, it1, s1_x1, h104,
        MemWidth.bytes, List.mem_singleton] at hacc
      subst hacc; simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨j, hj, rfl⟩
      exact Or.inr (hVal104Read j hj)
    · simp [mkEvent, dataAccesses, it2] at hacc
    · simp [mkEvent, dataAccesses, it3] at hacc
    · simp [mkEvent, dataAccesses, it4] at hacc
    · simp only [mkEvent, dataAccesses, evalAddrMode, it5, s5_x2,
        show addr a.out + 0#64 = addr a.out by simp, MemWidth.bytes, List.mem_singleton] at hacc
      subst hacc; simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨j, hj, rfl⟩
      exact Or.inr (hOutWrite j hj)
    · simp [mkEvent, dataAccesses, it6] at hacc
    · simp [mkEvent, dataAccesses, it7] at hacc
  · have ha0 : (mkEvent it0 sMid).accesses = [⟨false, addr (a.validator + 96), 8⟩] := by
      simp [mkEvent, dataAccesses, evalAddrMode, it0, hMidX1, h96, MemWidth.bytes]
    have ha1 : (mkEvent it1 s1).accesses = [⟨false, addr (a.validator + 104), 8⟩] := by
      simp [mkEvent, dataAccesses, evalAddrMode, it1, s1_x1, h104, MemWidth.bytes]
    have ha2 : (mkEvent it2 s2).accesses = [] := by simp [mkEvent, dataAccesses, it2]
    have ha3 : (mkEvent it3 s3).accesses = [] := by simp [mkEvent, dataAccesses, it3]
    have ha4 : (mkEvent it4 s4).accesses = [] := by simp [mkEvent, dataAccesses, it4]
    have ha5 : (mkEvent it5 s5).accesses = [⟨true, addr a.out, 8⟩] := by
      simp [mkEvent, dataAccesses, evalAddrMode, it5, s5_x2, show addr a.out + 0#64 = addr a.out by simp, MemWidth.bytes]
    have ha6 : (mkEvent it6 s6).accesses = [] := by simp [mkEvent, dataAccesses, it6]
    have ha7 : (mkEvent it7 s7).accesses = [] := by simp [mkEvent, dataAccesses, it7]
    unfold dataBytes
    simp only [evs, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7]
    rfl
  · have ha0 : (mkEvent it0 sMid).accesses = [⟨false, addr (a.validator + 96), 8⟩] := by
      simp [mkEvent, dataAccesses, evalAddrMode, it0, hMidX1, h96, MemWidth.bytes]
    have ha1 : (mkEvent it1 s1).accesses = [⟨false, addr (a.validator + 104), 8⟩] := by
      simp [mkEvent, dataAccesses, evalAddrMode, it1, s1_x1, h104, MemWidth.bytes]
    have ha2 : (mkEvent it2 s2).accesses = [] := by simp [mkEvent, dataAccesses, it2]
    have ha3 : (mkEvent it3 s3).accesses = [] := by simp [mkEvent, dataAccesses, it3]
    have ha4 : (mkEvent it4 s4).accesses = [] := by simp [mkEvent, dataAccesses, it4]
    have ha5 : (mkEvent it5 s5).accesses = [⟨true, addr a.out, 8⟩] := by
      simp [mkEvent, dataAccesses, evalAddrMode, it5, s5_x2, show addr a.out + 0#64 = addr a.out by simp, MemWidth.bytes]
    have ha6 : (mkEvent it6 s6).accesses = [] := by simp [mkEvent, dataAccesses, it6]
    have ha7 : (mkEvent it7 s7).accesses = [] := by simp [mkEvent, dataAccesses, it7]
    unfold dataBytes
    simp only [evs, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7]
    rfl
  · simp [calls, evs, mkEvent, it0, it1, it2, it3, it4, it5, it6, it7]

private theorem exec_summary (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hEnt : entry m a) (hImg : HasImage e a.preset)
    (hAdm : Admissible (argsList a) (spec.stackBound .arm64 m a)
      (spec.readable m a) (spec.writable m a) e m) :
    ∃ evs f,
      DWalk e.prog e.mkEvent 0 e.state f evs ∧
      evs.length = tailStart a.preset + 8 ∧
      f.readReg64 (argReg 0) = BitVec.ofNat 64 Status.OK ∧
      Returned e f ∧
      (∀ p, ¬spec.writable m a p → f.mem.read8 p = m p) ∧
      HoldsU64 f.mem.read8 a.out (if eligibleBool m a then 1 else 0) ∧
      (∀ ev ∈ evs, (e.state.sp - ev.low).toNat = 0) ∧
      (∀ ev ∈ evs, ∀ acc ∈ ev.accesses, ∀ p ∈ acc.addresses,
        stack e p ∨ (if acc.write then spec.writable m a p else spec.readable m a p)) ∧
      dataBytes e false evs = (allReadAddrs a).filter
        (fun p => !(decide (stack e p)) && !(decide (image e p))) ∧
      dataBytes e true evs = ((List.range 8).map fun j => addr a.out + BitVec.ofNat 64 j).filter
        (fun p => !(decide (stack e p)) && !(decide (image e p))) ∧
      calls e evs = [] := by
  have ⟨_, hSFits, _, _hVFits, _, _hOFits, _, _⟩ := hEnt
  obtain ⟨hText, hOff, hProg, hMkEv⟩ := hImg
  have hLoaded : (Arm64.Program.ofWords e.base (presetWords a.preset).toList).CodeLoaded e.state.mem := by
    rw [← hProg]; exact hAdm.loaded
  have hPc0 : e.state.pc = e.base := by rw [hAdm.pc, hOff]; simp
  have hX0 : e.state.readReg64 (.gpr 0#5) = addr a.state := by
    simpa [argReg, argsList, addr] using hAdm.argRegs 0 (by simp [argsList])
  have hX1 : e.state.readReg64 (.gpr 1#5) = addr a.validator := by
    simpa [argReg, argsList, addr] using hAdm.argRegs 1 (by simp [argsList])
  have hX2 : e.state.readReg64 (.gpr 2#5) = addr a.out := by
    simpa [argReg, argsList, addr] using hAdm.argRegs 2 (by simp [argsList])
  have hStateBound : finalizedEpochOffset a.preset + 8 ≤ beaconStateMinBytes a.preset := by
    cases a.preset <;> decide
  have hStRead : ∀ j < 8, spec.readable m a (addr (a.state + finalizedEpochOffset a.preset) + BitVec.ofNat 64 j) :=
    fun j hj => Or.inl (addr_within_sub hSFits hStateBound hj)
  have hCanR_st : e.state.mem.canRead (addr (a.state + finalizedEpochOffset a.preset)) 8 = true :=
    canRead8_of_canRead1 e.state.mem (addr (a.state + finalizedEpochOffset a.preset))
      fun j hj => hAdm.readPerm _ (hStRead j hj)
  have hStateOff : addr a.state + BitVec.ofNat 64 (finalizedEpochOffset a.preset) =
      addr (a.state + finalizedEpochOffset a.preset) := by
    apply BitVec.eq_of_toNat_eq; simp [addr, BitVec.toNat_add, Nat.mod_add_mod]

  cases hPre : a.preset
  · -- .mainnet: 3-instruction prefix (movz x16, #0x1c0; movk x16, #0x29, lsl #16; ldr x3, [x0, x16])
    have hLoadedM : (Arm64.Program.ofWords e.base (presetWords .mainnet).toList).CodeLoaded e.state.mem := by
      simpa [hPre] using hLoaded
    have hProgM : e.prog = Arm64.Program.ofWords e.base (presetWords .mainnet).toList := by
      simpa [hPre] using hProg
    have f0 : e.prog.fetchMem e.state.mem e.state.pc = some im0 := by
      have hpc0' : e.state.pc = e.base + BitVec.ofNat 64 (4 * 0) := by rw [hPc0]; simp
      rw [hpc0', hProgM]
      have hft := fetch_word_at e.base (presetWords .mainnet) e.state.mem hLoadedM ⟨0, by decide⟩
      dsimp only at hft; rw [hft]; exact decm0
    obtain ⟨s1, hs1⟩ : ∃ s1, s1 = e.prog.evalInst im0 e.state := ⟨_, rfl⟩
    have s1_eq : s1 = { e.state with
        regs := e.state.regs.write 16#5 0x1c0#64,
        pc := e.base + BitVec.ofNat 64 (4 * 1) } := by
      rw [hs1]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
      simp only [im0, execMoveWide, Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC, hPc0]
      congr 1
    have hSt1 : s1.status = .Running := by rw [s1_eq]; exact hAdm.running
    have f1 : e.prog.fetchMem s1.mem s1.pc = some im1 := by
      rw [show s1.mem = e.state.mem by rw [s1_eq], show s1.pc = e.base + BitVec.ofNat 64 (4 * 1) by rw [s1_eq], hProgM]
      have hft := fetch_word_at e.base (presetWords .mainnet) e.state.mem hLoadedM ⟨1, by decide⟩
      rw [hft]; exact decm1
    obtain ⟨s2, hs2⟩ : ∃ s2, s2 = e.prog.evalInst im1 s1 := ⟨_, rfl⟩
    have s1_x16 : s1.regs.read 16#5 = 0x1c0#64 := by rw [s1_eq, regFile_read_write_same]
    have s2_eq : s2 = { s1 with
        regs := s1.regs.write 16#5 0x2901c0#64,
        pc := e.base + BitVec.ofNat 64 (4 * 2) } := by
      rw [hs2]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
      simp only [im1, execMoveWide, Arm64.State.readReg, Arm64.State.readReg64,
        show (16#5 : BitVec 5) ≠ 31#5 by decide, beq_iff_eq, ite_false, s1_x16,
        Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC,
        show s1.pc = e.base + BitVec.ofNat 64 (4 * 1) by rw [s1_eq]]
      congr 1
      rw [BitVec.add_assoc]; rfl
    have hSt2 : s2.status = .Running := by rw [s2_eq]; exact hSt1
    have f2 : e.prog.fetchMem s2.mem s2.pc = some im2 := by
      rw [show s2.mem = e.state.mem by rw [s2_eq, s1_eq], show s2.pc = e.base + BitVec.ofNat 64 (4 * 2) by rw [s2_eq], hProgM]
      have hft := fetch_word_at e.base (presetWords .mainnet) e.state.mem hLoadedM ⟨2, by decide⟩
      rw [hft]; exact decm2
    obtain ⟨s3, hs3⟩ : ∃ s3, s3 = e.prog.evalInst im2 s2 := ⟨_, rfl⟩
    have s2_x0 : s2.readReg64 (.gpr 0#5) = addr a.state := by
      rw [s2_eq, Arm64.State.readReg64]
      simp only [beq_iff_eq, show (0#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
      rw [regFile_read_write_ne _ _ (by decide : (0#5 : BitVec 5) ≠ 16#5), s1_eq,
        regFile_read_write_ne _ _ (by decide : (0#5 : BitVec 5) ≠ 16#5)]
      exact hX0
    have s2_x16 : s2.readReg64 (.gpr 16#5) = 0x2901c0#64 := by
      rw [s2_eq, Arm64.State.readReg64]
      simp only [beq_iff_eq, show (16#5 : BitVec 5) ≠ 31#5 by decide, ite_false, regFile_read_write_same]
    have hOffMain : addr a.state + extendVal .W64 (0x2901c0#64) .UXTX 0 =
        addr (a.state + finalizedEpochOffset .mainnet) := by
      simp only [extendVal, BitVec.shiftLeft_zero]
      simpa [hPre, finalizedEpochOffset] using hStateOff
    have hEaMain : evalAddrMode s2 (.RegOffset (.gpr 0#5) (.gpr 16#5) .UXTX 0) =
        (addr (a.state + finalizedEpochOffset .mainnet), none) := by
      simp only [evalAddrMode, s2_x0, s2_x16, hOffMain]
    have s3_eq : s3 = { s2 with
        regs := s2.regs.write 3#5 (e.state.mem.read64 (addr (a.state + finalizedEpochOffset .mainnet))),
        pc := e.base + BitVec.ofNat 64 (4 * 3) } := by
      rw [hs3]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
      have hCanR_m : e.state.mem.canRead (addr (a.state + finalizedEpochOffset .mainnet)) 8 = true :=
        hPre ▸ hCanR_st
      simp only [im2, execLdr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, hEaMain,
        MemWidth.bytes, show s2.mem = e.state.mem by rw [s2_eq, s1_eq], hCanR_m,
        Bool.not_true, Bool.false_eq_true, ite_false,
        show (3#5 == 31#5) = false from rfl,
        Arm64.Memory.readSized, Arm64.State.writeReg,
        Arm64.State.writeReg64, Arm64.State.advancePC, show s2.pc = e.base + BitVec.ofNat 64 (4 * 2) by rw [s2_eq],
        BitVec.add_assoc]
      rfl
    have hMidX3 : s3.readReg64 (.gpr 3#5) = e.state.mem.read64 (addr (a.state + finalizedEpochOffset a.preset)) := by
      rw [hPre, s3_eq, Arm64.State.readReg64]
      simp only [beq_iff_eq, show (3#5 : BitVec 5) ≠ 31#5 by decide, ite_false, regFile_read_write_same]
    have hMidX1 : s3.readReg64 (.gpr 1#5) = addr a.validator := by
      rw [s3_eq, Arm64.State.readReg64]; simp only [beq_iff_eq, show (1#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
      rw [regFile_read_write_ne _ _ (by decide : (1#5 : BitVec 5) ≠ 3#5), s2_eq,
        regFile_read_write_ne _ _ (by decide : (1#5 : BitVec 5) ≠ 16#5), s1_eq,
        regFile_read_write_ne _ _ (by decide : (1#5 : BitVec 5) ≠ 16#5)]
      exact hX1
    have hMidX2 : s3.readReg64 (.gpr 2#5) = addr a.out := by
      rw [s3_eq, Arm64.State.readReg64]; simp only [beq_iff_eq, show (2#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
      rw [regFile_read_write_ne _ _ (by decide : (2#5 : BitVec 5) ≠ 3#5), s2_eq,
        regFile_read_write_ne _ _ (by decide : (2#5 : BitVec 5) ≠ 16#5), s1_eq,
        regFile_read_write_ne _ _ (by decide : (2#5 : BitVec 5) ≠ 16#5)]
      exact hX2
    have hMidOther : ∀ r : BitVec 5, r ≠ 3#5 → r ≠ 16#5 → r ≠ 31#5 →
        s3.readReg64 (.gpr r) = e.state.readReg64 (.gpr r) := by
      intro r hr3 hr16 hr31
      rw [s3_eq, Arm64.State.readReg64, Arm64.State.readReg64]
      simp only [beq_iff_eq, hr31, ite_false]
      rw [regFile_read_write_ne _ _ hr3, s2_eq, regFile_read_write_ne _ _ hr16,
        s1_eq, regFile_read_write_ne _ _ hr16]
    obtain ⟨tailEvs, f, hTailW, hTailLen, hTailX0, hTailRet, hTailUnch, hTailOut,
        hTailStk, hTailAcc, hTailReads, hTailWrites, hTailCalls⟩ :=
      tail_exec e m a hEnt ⟨hText, hOff, hProg, hMkEv⟩ hAdm s3
        (by rw [s3_eq]; exact hSt2)
        (by rw [s3_eq, hPre]; rfl)
        (by rw [s3_eq, s2_eq, s1_eq])
        (by rw [s3_eq, s2_eq, s1_eq])
        hMidX3 hMidX1 hMidX2 hMidOther
    let pfxEvs : List Event := [mkEvent im0 e.state, mkEvent im1 s1, mkEvent im2 s2]
    have hWalk : DWalk e.prog e.mkEvent 0 e.state f (pfxEvs ++ tailEvs) := by
      rw [hMkEv]
      refine dwalk_flat_step hAdm.running f0 rfl rfl ?_; rw [← hs1]
      refine dwalk_flat_step hSt1 f1 rfl rfl ?_; rw [← hs2]
      refine dwalk_flat_step hSt2 f2 rfl rfl ?_; rw [← hs3]
      exact hMkEv ▸ hTailW
    refine ⟨pfxEvs ++ tailEvs, f, hWalk, by simp [pfxEvs, hTailLen, tailStart],
      hTailX0, hTailRet, hTailUnch, hTailOut, ?_, ?_, ?_, ?_, ?_⟩
    · intro ev hev
      rw [List.mem_append] at hev
      rcases hev with hp | ht
      · simp only [pfxEvs, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl <;>
          simp [mkEvent, s1_eq, s2_eq]
      · exact hTailStk ev ht
    · intro ev hev acc hacc p hp
      rw [List.mem_append] at hev
      rcases hev with hp0 | ht
      · simp only [pfxEvs, List.mem_cons, List.not_mem_nil, or_false] at hp0
        rcases hp0 with rfl | rfl | rfl
        · simp [mkEvent, dataAccesses, im0] at hacc
        · simp [mkEvent, dataAccesses, im1] at hacc
        · simp only [mkEvent, dataAccesses, evalAddrMode, im2, s2_x0, s2_x16, hOffMain,
            MemWidth.bytes, List.mem_singleton] at hacc
          subst hacc; simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
          rcases hp with ⟨j, hj, rfl⟩
          exact Or.inr (Or.inl (addr_within_sub (hPre ▸ hSFits) (hPre ▸ hStateBound) hj))
      · exact hTailAcc ev ht acc hacc p hp
    · rw [dataBytes_append, hTailReads]
      have ha0 : (mkEvent im0 e.state).accesses = [] := by simp [mkEvent, dataAccesses, im0]
      have ha1 : (mkEvent im1 s1).accesses = [] := by simp [mkEvent, dataAccesses, im1]
      have ha2 : (mkEvent im2 s2).accesses = [⟨false, addr (a.state + finalizedEpochOffset .mainnet), 8⟩] := by
        simp [mkEvent, dataAccesses, evalAddrMode, im2, s2_x0, s2_x16, hOffMain, MemWidth.bytes]
      have hPfxR : dataBytes e false pfxEvs =
          ((List.range 8).map fun j => addr (a.state + finalizedEpochOffset a.preset) + BitVec.ofNat 64 j).filter
            (fun p => !(decide (stack e p)) && !(decide (image e p))) := by
        unfold dataBytes
        simp only [pfxEvs, List.flatMap_cons, List.flatMap_nil, List.append_nil, ha0, ha1, ha2, hPre]
        rfl
      rw [hPfxR, ← List.filter_append]
      rfl
    · rw [dataBytes_append, hTailWrites]
      have hPfxW : dataBytes e true pfxEvs = [] := by
        simp [dataBytes, pfxEvs, mkEvent, dataAccesses, evalAddrMode, im0, im1, im2]
      rw [hPfxW, List.nil_append]
    · rw [calls_append, hTailCalls]
      simp [calls, pfxEvs, mkEvent, im0, im1, im2]

  · -- .minimal: 1-instruction prefix (ldr x3, [x0, #0x1bc0])
    have hLoadedN : (Arm64.Program.ofWords e.base (presetWords .minimal).toList).CodeLoaded e.state.mem := by
      simpa [hPre] using hLoaded
    have hProgN : e.prog = Arm64.Program.ofWords e.base (presetWords .minimal).toList := by
      simpa [hPre] using hProg
    have f0 : e.prog.fetchMem e.state.mem e.state.pc = some in0 := by
      have hpc0' : e.state.pc = e.base + BitVec.ofNat 64 (4 * 0) := by rw [hPc0]; simp
      rw [hpc0', hProgN]
      have hft := fetch_word_at e.base (presetWords .minimal) e.state.mem hLoadedN ⟨0, by decide⟩
      dsimp only at hft; rw [hft]; exact decn0
    obtain ⟨s1, hs1⟩ : ∃ s1, s1 = e.prog.evalInst in0 e.state := ⟨_, rfl⟩
    have hOffMin : addr a.state + 0x1bc0#64 = addr (a.state + finalizedEpochOffset .minimal) := by
      simpa [hPre, finalizedEpochOffset] using hStateOff
    have s1_eq : s1 = { e.state with
        regs := e.state.regs.write 3#5 (e.state.mem.read64 (addr (a.state + finalizedEpochOffset .minimal))),
        pc := e.base + BitVec.ofNat 64 (4 * 1) } := by
      rw [hs1]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
      have hCanR_n : e.state.mem.canRead (addr (a.state + finalizedEpochOffset .minimal)) 8 = true :=
        hPre ▸ hCanR_st
      simp only [in0, execLdr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode,
        hX0, hOffMin, MemWidth.bytes, hCanR_n,
        Bool.not_true, Bool.false_eq_true, ite_false,
        show (3#5 == 31#5) = false from rfl,
        Arm64.Memory.readSized, Arm64.State.writeReg,
        Arm64.State.writeReg64, Arm64.State.advancePC, hPc0]
    have hMidX3 : s1.readReg64 (.gpr 3#5) = e.state.mem.read64 (addr (a.state + finalizedEpochOffset a.preset)) := by
      rw [hPre, s1_eq, Arm64.State.readReg64]
      simp only [beq_iff_eq, show (3#5 : BitVec 5) ≠ 31#5 by decide, ite_false, regFile_read_write_same]
    have hMidX1 : s1.readReg64 (.gpr 1#5) = addr a.validator := by
      rw [s1_eq, Arm64.State.readReg64]; simp only [beq_iff_eq, show (1#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
      rw [regFile_read_write_ne _ _ (by decide : (1#5 : BitVec 5) ≠ 3#5)]
      exact hX1
    have hMidX2 : s1.readReg64 (.gpr 2#5) = addr a.out := by
      rw [s1_eq, Arm64.State.readReg64]; simp only [beq_iff_eq, show (2#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
      rw [regFile_read_write_ne _ _ (by decide : (2#5 : BitVec 5) ≠ 3#5)]
      exact hX2
    have hMidOther : ∀ r : BitVec 5, r ≠ 3#5 → r ≠ 16#5 → r ≠ 31#5 →
        s1.readReg64 (.gpr r) = e.state.readReg64 (.gpr r) := by
      intro r hr3 _ hr31
      rw [s1_eq, Arm64.State.readReg64, Arm64.State.readReg64]
      simp only [beq_iff_eq, hr31, ite_false]
      exact regFile_read_write_ne _ _ hr3
    obtain ⟨tailEvs, f, hTailW, hTailLen, hTailX0, hTailRet, hTailUnch, hTailOut,
        hTailStk, hTailAcc, hTailReads, hTailWrites, hTailCalls⟩ :=
      tail_exec e m a hEnt ⟨hText, hOff, hProg, hMkEv⟩ hAdm s1
        (by rw [s1_eq]; exact hAdm.running)
        (by rw [s1_eq, hPre]; rfl)
        (by rw [s1_eq])
        (by rw [s1_eq])
        hMidX3 hMidX1 hMidX2 hMidOther
    let pfxEvs : List Event := [mkEvent in0 e.state]
    have hWalk : DWalk e.prog e.mkEvent 0 e.state f (pfxEvs ++ tailEvs) := by
      rw [hMkEv]
      refine dwalk_flat_step hAdm.running f0 rfl rfl ?_; rw [← hs1]
      exact hMkEv ▸ hTailW
    refine ⟨pfxEvs ++ tailEvs, f, hWalk, by simp [pfxEvs, hTailLen, tailStart],
      hTailX0, hTailRet, hTailUnch, hTailOut, ?_, ?_, ?_, ?_, ?_⟩
    · intro ev hev
      rw [List.mem_append] at hev
      rcases hev with hp | ht
      · simp only [pfxEvs, List.mem_singleton] at hp; subst hp
        simp [mkEvent]
      · exact hTailStk ev ht
    · intro ev hev acc hacc p hp
      rw [List.mem_append] at hev
      rcases hev with hp0 | ht
      · simp only [pfxEvs, List.mem_singleton] at hp0; subst hp0
        simp only [mkEvent, dataAccesses, evalAddrMode, in0, hX0, hOffMin,
          MemWidth.bytes, List.mem_singleton] at hacc
        subst hacc; simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
        rcases hp with ⟨j, hj, rfl⟩
        exact Or.inr (Or.inl (addr_within_sub (hPre ▸ hSFits) (hPre ▸ hStateBound) hj))
      · exact hTailAcc ev ht acc hacc p hp
    · rw [dataBytes_append, hTailReads]
      have ha0 : (mkEvent in0 e.state).accesses = [⟨false, addr (a.state + finalizedEpochOffset .minimal), 8⟩] := by
        simp [mkEvent, dataAccesses, evalAddrMode, in0, hX0, hOffMin, MemWidth.bytes]
      have hPfxR : dataBytes e false pfxEvs =
          ((List.range 8).map fun j => addr (a.state + finalizedEpochOffset a.preset) + BitVec.ofNat 64 j).filter
            (fun p => !(decide (stack e p)) && !(decide (image e p))) := by
        unfold dataBytes
        simp only [pfxEvs, List.flatMap_cons, List.flatMap_nil, List.append_nil, ha0, hPre]
        rfl
      rw [hPfxR, ← List.filter_append]
      rfl
    · rw [dataBytes_append, hTailWrites]
      have hPfxW : dataBytes e true pfxEvs = [] := by
        simp [dataBytes, pfxEvs, mkEvent, dataAccesses, evalAddrMode, in0]
      rw [hPfxW, List.nil_append]
    · rw [calls_append, hTailCalls]
      simp [calls, pfxEvs, mkEvent, in0]

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a hEnt ⟨hImg, hAdm⟩
  change Env at e
  obtain ⟨evs, f, hWalk, hLen, hX0, hRet, hUnch, hOut, hStk, hAcc, _hReads, _hWrites, hCalls⟩ :=
    exec_summary e m a hEnt hImg hAdm
  refine ⟨⟨f, project e f evs, evs, hWalk, rfl⟩, ?_⟩
  rintro f' run' ⟨evs', hWalk', hProj'⟩
  obtain ⟨rfl, rfl⟩ := DWalk.unique hWalk hWalk'
  subst hProj'
  have hStatus0 : (f.readReg64 (argReg 0)).toNat = Status.OK := by
    rw [hX0]; rfl
  refine ⟨⟨⟨hStatus0, hOut⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩, hRet⟩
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
    exact absurd hStatus0 hnz
  · intro _; rfl
  · intro c hc
    dsimp only [project] at hc
    rw [hCalls] at hc
    cases hc
  · show stackUse e evs ≤ 0
    have h0 : stackUse e evs = 0 := stackUse_eq_zero_of_sp e evs (fun ev hev => by
      have := hStk ev hev
      bv_omega)
    omega
  · show evs.length ≤ 11
    rw [hLen]
    cases a.preset <;> decide

theorem publicTrace : spec.PublicTrace machine := by
  rintro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hEnt₁ hEnt₂ ⟨hImg₁, hAdm₁⟩ ⟨hImg₂, hAdm₂⟩
    hSame _hAgree ⟨ev₁, hW₁, hP₁⟩ ⟨ev₂, hW₂, hP₂⟩
  change Env at e₁ e₂
  obtain ⟨evs₁, fn₁, hw₁, hl₁, _, _, _, _, _, _, hrds₁, hwrs₁, hcls₁⟩ :=
    exec_summary e₁ m₁ a hEnt₁ hImg₁ hAdm₁
  obtain ⟨evs₂, fn₂, hw₂, hl₂, _, _, _, _, _, _, hrds₂, hwrs₂, hcls₂⟩ :=
    exec_summary e₂ m₂ a hEnt₂ hImg₂ hAdm₂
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
  dsimp only [project]
  rw [hrds₁, hrds₂, hwrs₁, hwrs₂, hcls₁, hcls₂]
  refine ⟨hFilterEq _, hFilterEq _, rfl, rfl, ?_⟩
  show (project e₁ fn₁ evs₁).steps = (project e₂ fn₂ evs₂).steps
  simp [project, hl₁, hl₂]

section Witness

private def wBase : BitVec 64 := 0x400000#64
private def wSp : BitVec 64 := 0x500000#64
private def wLr : BitVec 64 := 0x600000#64
private def wProg : Arm64.Program := Arm64.Program.ofWords wBase words1.toList
private def wArgs : Args := ⟨.minimal, 0x100000, 0x200000, 0x300000⟩

private def wMem : Arm64.Memory :=
  ⟨fun p =>
    if (p - wBase).toNat < 36 then
      some (some Perm.rx, wProg.code[(p - wBase).toNat]!)
    else if (0x100000 ≤ p.toNat ∧ p.toNat < 0x101be8) ∨
        (0x200000 ≤ p.toNat ∧ p.toNat < 0x200080) ∨
        (0x300000 ≤ p.toNat ∧ p.toNat < 0x300008) then
      some (some Perm.rw, 0#8)
    else none⟩

private def wState : Arm64.State :=
  { regs := ⟨fun i =>
      if i = 0#5 then 0x100000#64
      else if i = 1#5 then 0x200000#64
      else if i = 2#5 then 0x300000#64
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
    textBytes := 36
    calleeName := fun _ => ""
    mkEvent := mkEvent
    stackBytes := 0
    entryOffset := 0 }

private def wRefMem : Lantern.Reference.Memory := fun p => wMem.read8 p

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  refine ⟨wEnv, wRefMem, wArgs, ?_, ?_, ?_⟩
  · refine ⟨by decide, by simp [Fits, wArgs, beaconStateMinBytes],
      by decide, by simp [Fits, wArgs],
      by decide, by simp [Fits, wArgs], ?_, ?_⟩
    · right; simp only [wArgs, beaconStateMinBytes]; omega
    · right; simp only [wArgs]; omega
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · refine ⟨?_, by decide, rfl, rfl, fun _ => rfl, by decide, ?_, ?_, by decide, rfl,
      by decide, ?_, ?_, ?_, ?_, ?_⟩
    · unfold Arm64.Program.CodeLoaded
      change wBase.toNat % 4 = 0 ∧ wBase.toNat + wProg.code.length ≤ 2 ^ 64 ∧
        ∀ (i : Nat) (hi : i < wProg.code.length),
          wMem.read8 (wBase + BitVec.ofNat 64 i) = wProg.code[i] ∧
            wMem.perm (wBase + BitVec.ofNat 64 i) = some Perm.rx ∧
              wMem.isLazyFree (wBase + BitVec.ofNat 64 i) = false
      have hLen : wProg.code.length = 36 := by
        change (Arm64.Program.ofWords wBase words1.toList).code.length = 36
        rw [ofWords_code_length]; decide
      refine ⟨by decide, by rw [hLen]; decide, fun i hi => ?_⟩
      have hi36 : i < 36 := by rw [hLen] at hi; exact hi
      have hSub : (wBase + BitVec.ofNat 64 i) - wBase = BitVec.ofNat 64 i := by
        rw [BitVec.add_comm, BitVec.add_sub_cancel]
      have hMod : (BitVec.ofNat 64 i).toNat = i := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      simp only [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, wMem, hSub, hMod,
        hi36, ite_true]
      exact ⟨by simp [hi], rfl, rfl⟩
    · intro i hi
      match i with
      | 0 => rfl
      | 1 => rfl
      | 2 => rfl
      | _ + 3 => change _ + 3 < 3 at hi; omega
    · intro x hx
      simp only [argsList, wArgs, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> omega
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
      have hRange : (0x100000 ≤ p.toNat ∧ p.toNat < 0x101be8) ∨
          (0x200000 ≤ p.toNat ∧ p.toNat < 0x200080) := by
        simp only [spec, readable, Within, wArgs, beaconStateMinBytes] at hp; omega
      have hNotCode : ¬((p - wBase).toNat < 36) := by
        intro hc
        have hb : wBase.toNat = 0x400000 := by decide
        have hSub : (p - wBase).toNat = 2 ^ 64 + p.toNat - wBase.toNat := by
          rw [BitVec.toNat_sub]; omega
        rw [hb] at hSub; omega
      have hIf : (0x100000 ≤ p.toNat ∧ p.toNat < 0x101be8) ∨
          (0x200000 ≤ p.toNat ∧ p.toNat < 0x200080) ∨
          (0x300000 ≤ p.toNat ∧ p.toNat < 0x300008) := by omega
      have hMemRw : wMem.perm p = some Perm.rw ∧ wMem.isLazyFree p = false := by
        simp only [Arm64.Memory.perm, Arm64.Memory.isLazyFree, wMem, hNotCode, ite_false,
          hIf, ite_true]
        exact ⟨rfl, rfl⟩
      simp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
        wEnv, wState, hMemRw.1, hMemRw.2]
      rfl
    · intro p hp
      have hRange : 0x300000 ≤ p.toNat ∧ p.toNat < 0x300008 := by
        simp only [spec, writable, Within, wArgs] at hp; omega
      have hNotCode : ¬((p - wBase).toNat < 36) := by
        intro hc
        have hb : wBase.toNat = 0x400000 := by decide
        have hSub : (p - wBase).toNat = 2 ^ 64 + p.toNat - wBase.toNat := by
          rw [BitVec.toNat_sub]; omega
        rw [hb] at hSub; omega
      have hIf : (0x100000 ≤ p.toNat ∧ p.toNat < 0x101be8) ∨
          (0x200000 ≤ p.toNat ∧ p.toNat < 0x200080) ∨
          (0x300000 ≤ p.toNat ∧ p.toNat < 0x300008) := by omega
      have hMemRw : wMem.perm p = some Perm.rw ∧ wMem.isLazyFree p = false := by
        simp only [Arm64.Memory.perm, Arm64.Memory.isLazyFree, wMem, hNotCode, ite_false,
          hIf, ite_true]
        exact ⟨rfl, rfl⟩
      simp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm,
        Arm64.Memory.allNoLazyFree, wEnv, wState, hMemRw.1, hMemRw.2]
      exact ⟨rfl, rfl⟩
end Witness

end Lantern.ARM64.lantern_is_eligible_for_activation
