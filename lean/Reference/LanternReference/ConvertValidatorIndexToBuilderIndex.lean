import EthLib.Consensus.Builders
import LanternReference.Common

/-!
EthLib-backed reference and ISA-independent `Lantern.Contract.Spec` for
`lantern_convert_validator_index_to_builder_index` (`docs/reference/block-processing.md`,
`Role: L1`, `ARCHITECTURE.md` sections 3, 6, 8).
-/
namespace Lantern.Reference.ConvertValidatorIndexToBuilderIndex

open Lantern.Reference
open Lantern.Contract
open Lantern.Models

/-- ABI pointer arguments for `lantern_convert_validator_index_to_builder_index(validator_index, out)`. -/
structure Args where
  validatorIndex : Nat
  out : Nat
  deriving DecidableEq, Repr

/-- Pointer arguments in signature order. -/
def argsList (x : Args) : List Nat := [x.validatorIndex, x.out]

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

/-- EthLib reference value: `(EthLib.Consensus.convertValidatorIndexToBuilderIndex index).toNat`. -/
def ref (m : Memory) (x : Args) : Nat :=
  (EthLib.Consensus.convertValidatorIndexToBuilderIndex
    (UInt64.ofNat (u64At m x.validatorIndex))).toNat

theorem ref_lt (m : Memory) (x : Args) : ref m x < 2 ^ 64 :=
  (EthLib.Consensus.convertValidatorIndexToBuilderIndex
    (UInt64.ofNat (u64At m x.validatorIndex))).toBitVec.isLt

theorem ref_eq_clear40 (m : Memory) (x : Args) :
    ref m x = (BitVec.ofNat 64 (u64At m x.validatorIndex) &&& ~~~(1#64 <<< 40)).toNat := by
  unfold ref EthLib.Consensus.convertValidatorIndexToBuilderIndex
    EthLib.Consensus.BUILDER_INDEX_FLAG
  change (((UInt64.ofNat (u64At m x.validatorIndex)).toBitVec &&&
    ~~~((2 ^ 40 : UInt64).toBitVec))).toNat = _
  have h1 : (UInt64.ofNat (u64At m x.validatorIndex)).toBitVec =
      BitVec.ofNat 64 (u64At m x.validatorIndex) := rfl
  have h2 : (2 ^ 40 : UInt64).toBitVec = (1#64 <<< 40) := by decide
  rw [h1, h2]

theorem ref_eq_mask (m : Memory) (x : Args) :
    ref m x = (BitVec.ofNat 64 (u64At m x.validatorIndex) &&& 0xfffffeffffffffff#64).toNat := by
  rw [ref_eq_clear40]
  have hm : ~~~(1#64 <<< 40) = 0xfffffeffffffffff#64 := by decide
  rw [hm]

def entry (_ : Memory) (x : Args) : Prop :=
  x.validatorIndex % 8 = 0 ∧ x.out % 8 = 0 ∧
  Fits x.validatorIndex 8 ∧ Fits x.out 8 ∧
  Apart x.validatorIndex 8 x.out 8

def readable (_ : Memory) (x : Args) (p : Address) : Prop :=
  Within x.validatorIndex 8 p

def writable (_ : Memory) (x : Args) (p : Address) : Prop :=
  Within x.out 8 p

def result (m : Memory) (x : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧
  HoldsU64 m' x.out (ref m x)

def stackBound (isa : Isa) (_ : Memory) (_ : Args) : Nat :=
  match isa with
  | .x86_64 => 8
  | .arm64 => 0
  | .riscv64 => 0

def spec : Spec Args where
  name := "lantern_convert_validator_index_to_builder_index"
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

end Lantern.Reference.ConvertValidatorIndexToBuilderIndex
