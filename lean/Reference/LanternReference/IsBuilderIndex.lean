import EthLib.Consensus.Builders
import LanternReference.Common

/-!
EthLib-backed reference and ISA-independent `Lantern.Contract.Spec` for
`lantern_is_builder_index` (`docs/reference/block-processing.md`, `Role: L1`,
Gloas-only `<fork>.o`, `ARCHITECTURE.md` sections 3, 6, 8).
-/
namespace Lantern.Reference.IsBuilderIndex

open Lantern.Reference
open Lantern.Contract
open Lantern.Models

/-- ABI pointer arguments for `lantern_is_builder_index(validator_index, out)`. -/
structure Args where
  validator_index : Nat
  out : Nat
  deriving DecidableEq, Repr

/-- Pointer arguments in signature order. -/
def argsList (a : Args) : List Nat := [a.validator_index, a.out]

theorem readLE_lt (m : Memory) (a w : Nat) : readLE m a w < 256 ^ w := by
  induction w generalizing a with
  | zero => simp [readLE]
  | succ w ih =>
    unfold readLE
    have hb : (byteAt m a).toNat < 256 := (byteAt m a).toBitVec.isLt
    have hr := ih (a + 1)
    rw [Nat.pow_succ']
    omega

theorem u64At_lt (m : Memory) (a : Nat) : u64At m a < 2 ^ 64 := by
  simpa [u64At] using readLE_lt m a 8

/-- EthLib reference predicate `EthLib.Consensus.isBuilderIndex`. -/
def ref (m : Memory) (a : Args) : Bool :=
  EthLib.Consensus.isBuilderIndex (UInt64.ofNat (u64At m a.validator_index))

theorem ref_eq_mask (m : Memory) (a : Args) :
    ref m a = decide ((BitVec.ofNat 64 (u64At m a.validator_index) &&& 0x10000000000#64) ≠ 0#64) := by
  unfold ref EthLib.Consensus.isBuilderIndex EthLib.Consensus.BUILDER_INDEX_FLAG
  have hflag : ((2 ^ 40 : UInt64).toBitVec) = 0x10000000000#64 := by decide
  have hzero : ((0 : UInt64).toBitVec) = 0#64 := rfl
  have hval : (UInt64.ofNat (u64At m a.validator_index)).toBitVec =
      BitVec.ofNat 64 (u64At m a.validator_index) := rfl
  have heq :
      (UInt64.ofNat (u64At m a.validator_index) &&& (2 ^ 40 : UInt64) = 0) ↔
      (BitVec.ofNat 64 (u64At m a.validator_index) &&& 0x10000000000#64 = 0#64) := by
    constructor
    · intro h
      have ht := congrArg UInt64.toBitVec h
      simpa only [UInt64.toBitVec_and, hval, hflag, hzero] using ht
    · intro h
      apply UInt64.eq_of_toBitVec_eq
      simpa only [UInt64.toBitVec_and, hval, hflag, hzero] using h
  apply Bool.eq_iff_iff.mpr
  simp only [bne_iff_ne, decide_eq_true_eq, ne_eq, heq]

theorem ref_if_eq_shr_and (m : Memory) (a : Args) :
    (if ref m a then (1#64 : BitVec 64) else 0#64) =
      ((BitVec.ofNat 64 (u64At m a.validator_index) >>> 40) &&& 1#64) := by
  rw [ref_eq_mask]
  generalize BitVec.ofNat 64 (u64At m a.validator_index) = x
  have hmask40 : (0x10000000000#64 : BitVec 64).getLsbD 40 = true := by decide
  have hmask_ne : ∀ j : Nat, j ≠ 40 → (0x10000000000#64 : BitVec 64).getLsbD j = false := by
    intro j hj
    simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit_eq_decide_div_mod_eq,
      decide_eq_false_iff_not]
    change ¬(((2 ^ 40) / 2 ^ j) % 2 = 1)
    rcases Nat.lt_or_gt_of_ne hj with hlt | hgt
    · rw [Nat.pow_div (Nat.le_of_lt hlt) (by decide)]
      have hpos : 0 < 40 - j := by omega
      rw [← Nat.sub_add_cancel hpos, Nat.pow_succ]
      omega
    · rw [Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by decide) hgt)]
      omega
  have h1_ne : ∀ k : Nat, k ≠ 0 → (1#64 : BitVec 64).getLsbD k = false := by
    intro k hk
    simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit_eq_decide_div_mod_eq,
      decide_eq_false_iff_not]
    have hgt : 1 < 2 ^ k := by
      have : 1 ≤ k := Nat.pos_of_ne_zero hk
      calc 1 < 2 ^ 1 := by decide
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) this
    rw [Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64), Nat.div_eq_of_lt hgt]
    omega
  by_cases h : x &&& 0x10000000000#64 = 0#64
  · simp only [h, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
    have h40 : x[40] = false := by
      have := congrArg (fun v : BitVec 64 => v.getLsbD 40) h
      simpa [BitVec.getLsbD_and, BitVec.getLsbD_zero, hmask40] using this
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    rw [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_zero]
    by_cases hk0 : k = 0
    · subst hk0; simp [h40]
    · simp [h1_ne k hk0]
  · simp only [h, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
    have hx40 : x[40] = true := by
      cases hxb : x.getLsbD 40
      · exfalso
        apply h
        apply BitVec.eq_of_getLsbD_eq
        intro j hj
        rw [BitVec.getLsbD_and, BitVec.getLsbD_zero]
        by_cases hj40 : j = 40
        · subst hj40
          have hxb' : x[40] = false := by simpa [BitVec.getLsbD_eq_getElem] using hxb
          simp [hxb']
        · simp [hmask_ne j hj40]
      · simpa [BitVec.getLsbD_eq_getElem] using hxb
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    rw [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight]
    by_cases hk0 : k = 0
    · subst hk0; simp [hx40]
    · simp [h1_ne k hk0]

def entry (_ : Memory) (a : Args) : Prop :=
  a.validator_index % 8 = 0 ∧ a.out % 8 = 0 ∧
  Fits a.validator_index 8 ∧ Fits a.out 8 ∧
  Apart a.validator_index 8 a.out 8

def readable (_ : Memory) (a : Args) (p : Address) : Prop :=
  Within a.validator_index 8 p

def writable (_ : Memory) (a : Args) (p : Address) : Prop :=
  Within a.out 8 p

def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧
  HoldsU64 m' a.out (if ref m a then 1 else 0)

def stackBound (isa : Isa) (_ : Memory) (_ : Args) : Nat :=
  match isa with
  | .x86_64 => 8
  | .arm64 => 0
  | .riscv64 => 0

def spec : Spec Args where
  name := "lantern_is_builder_index"
  entry := entry
  readable := readable
  writable := writable
  state := fun _ _ _ => False
  resourceFootprint := fun _ _ _ => False
  result := result
  sufficient := fun _ _ => True
  secret := fun _ _ _ => False
  callees := []
  effects := fun _ _ _ effs => effs = []
  stackBound := stackBound

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a s m' _ _ hres
  rw [hres.1]
  decide

end Lantern.Reference.IsBuilderIndex
