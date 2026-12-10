import EthLib.Consensus.Builders
import LanternReference.Common

/-!
EthLib-backed reference and ISA-independent `Lantern.Contract.Spec` for
`lantern_convert_builder_index_to_validator_index` (`docs/reference/block-processing.md`,
`Role: L1`, `ARCHITECTURE.md` sections 3, 6, 8).
-/
namespace Lantern.Reference.ConvertBuilderIndexToValidatorIndex

open Lantern.Reference
open Lantern.Contract
open Lantern.Models

/-- ABI pointer arguments for `lantern_convert_builder_index_to_validator_index(builder_index, out)`. -/
structure Args where
  builderIndex : Nat
  out : Nat
  deriving DecidableEq, Repr

/-- Pointer arguments in signature order. -/
def argsList (x : Args) : List Nat := [x.builderIndex, x.out]

/-- EthLib reference value for `lantern_convert_builder_index_to_validator_index`. -/
def ref (m : Memory) (x : Args) : Nat :=
  (EthLib.Consensus.convertBuilderIndexToValidatorIndex
    (UInt64.ofNat (u64At m x.builderIndex))).toNat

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
  have h := readLE_lt m a 8
  have hpow : (256 : Nat) ^ 8 = 2 ^ 64 := by decide
  rwa [hpow] at h

theorem ref_lt (m : Memory) (x : Args) : ref m x < 2 ^ 64 := by
  unfold ref
  exact (EthLib.Consensus.convertBuilderIndexToValidatorIndex
    (UInt64.ofNat (u64At m x.builderIndex))).toBitVec.isLt

theorem ref_eq_or (m : Memory) (x : Args) :
    ref m x = (u64At m x.builderIndex) ||| (2 ^ 40) := by
  unfold ref EthLib.Consensus.convertBuilderIndexToValidatorIndex
    EthLib.Consensus.BUILDER_INDEX_FLAG
  have hlt : u64At m x.builderIndex < 2 ^ 64 := u64At_lt m x.builderIndex
  have hflag : (2 ^ 40 : UInt64).toNat = 2 ^ 40 := by decide
  change (UInt64.ofNat (u64At m x.builderIndex) ||| (2 ^ 40 : UInt64)).toNat =
    u64At m x.builderIndex ||| 2 ^ 40
  rw [UInt64.toNat_or, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt, hflag]

theorem bitVec_ref (m : Memory) (x : Args) :
    BitVec.ofNat 64 (ref m x) =
      BitVec.ofNat 64 (u64At m x.builderIndex) ||| 0x0000010000000000#64 := by
  rw [ref_eq_or]
  apply BitVec.eq_of_toNat_eq
  have hlt1 : u64At m x.builderIndex < 2 ^ 64 := u64At_lt m x.builderIndex
  have hlt2 : 2 ^ 40 < 2 ^ 64 := by decide
  have hltOr : u64At m x.builderIndex ||| 2 ^ 40 < 2 ^ 64 := Nat.or_lt_two_pow hlt1 hlt2
  simp only [BitVec.toNat_ofNat, BitVec.toNat_or, Nat.mod_eq_of_lt hltOr,
    Nat.mod_eq_of_lt hlt1]

def entry (_ : Memory) (x : Args) : Prop :=
  x.builderIndex % 8 = 0 ∧ x.out % 8 = 0 ∧
  Fits x.builderIndex 8 ∧ Fits x.out 8 ∧
  Apart x.builderIndex 8 x.out 8

def readable (_ : Memory) (x : Args) (p : Address) : Prop :=
  Within x.builderIndex 8 p

def writable (_ : Memory) (x : Args) (p : Address) : Prop :=
  Within x.out 8 p

def result (m : Memory) (x : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧ HoldsU64 m' x.out (ref m x)

def stackBound (isa : Isa) (_ : Memory) (_ : Args) : Nat :=
  match isa with
  | .x86_64 => 8
  | .arm64 => 0
  | .riscv64 => 0

def spec : Spec Args where
  name := "lantern_convert_builder_index_to_validator_index"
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
  intro m x s m' _ _ hres
  rw [hres.1]
  decide

end Lantern.Reference.ConvertBuilderIndexToValidatorIndex
