import EthLib.Consensus.Accessors
import LanternReference.Common

/-!
EthLib-backed reference and ISA-independent `Lantern.Contract.Spec` for
`lantern_is_slashable_validator` (`docs/reference/helpers.md`, `Role: L1`,
`ARCHITECTURE.md` sections 3, 6, 8).
-/
namespace Lantern.Reference.IsSlashableValidator

open Lantern.Reference
open Lantern.Contract
open Lantern.Models

/-- ABI pointer arguments for `lantern_is_slashable_validator(validator, epoch, out)`. -/
structure Args where
  validator : Nat
  epoch : Nat
  out : Nat
  deriving DecidableEq, Repr

/-- Pointer arguments in signature order. -/
def argsList (x : Args) : List Nat := [x.validator, x.epoch, x.out]

/-- `n` consecutive bytes starting at `a` as a `Vector UInt8 n`. -/
def vectorBytesAt (m : Memory) (a n : Nat) : Vector UInt8 n :=
  Vector.ofFn fun i => byteAt m (a + i.val)

/-- Decode a portable `Validator` value at `a` (`include/types.inc`, 128 bytes). -/
def validatorAt (m : Memory) (a : Nat) : EthLib.Consensus.Validator :=
  { pubkey := ⟨vectorBytesAt m a 48⟩
    withdrawalCredentials := vectorBytesAt m (a + 48) 32
    effectiveBalance := UInt64.ofNat (u64At m (a + 80))
    slashed := u8At m (a + 88) != 0
    activationEligibilityEpoch := UInt64.ofNat (u64At m (a + 96))
    activationEpoch := UInt64.ofNat (u64At m (a + 104))
    exitEpoch := UInt64.ofNat (u64At m (a + 112))
    withdrawableEpoch := UInt64.ofNat (u64At m (a + 120)) }

/-- EthLib reference predicate `EthLib.Consensus.isSlashableValidator`. -/
def ref (m : Memory) (x : Args) : Bool :=
  EthLib.Consensus.isSlashableValidator
    (validatorAt m x.validator)
    (UInt64.ofNat (u64At m x.epoch))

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

theorem u8At_lt (m : Memory) (a : Nat) : u8At m a < 256 :=
  (byteAt m a).toBitVec.isLt

theorem ref_eq (m : Memory) (x : Args) :
    ref m x =
      (decide (u8At m (x.validator + 88) = 0) &&
       decide (u64At m (x.validator + 104) ≤ u64At m x.epoch) &&
       decide (u64At m x.epoch < u64At m (x.validator + 120))) := by
  unfold ref EthLib.Consensus.isSlashableValidator validatorAt
  dsimp only
  have h1 : (!(u8At m (x.validator + 88) != 0)) = decide (u8At m (x.validator + 88) = 0) := by
    by_cases hz : u8At m (x.validator + 88) = 0 <;> simp [hz]
  have hact := u64At_lt m (x.validator + 104)
  have hepo := u64At_lt m x.epoch
  have hwit := u64At_lt m (x.validator + 120)
  have h2 :
      decide (UInt64.ofNat (u64At m (x.validator + 104)) ≤ UInt64.ofNat (u64At m x.epoch)) =
      decide (u64At m (x.validator + 104) ≤ u64At m x.epoch) := by
    simp only [UInt64.le_iff_toNat_le, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt hact, Nat.mod_eq_of_lt hepo]
  have h3 :
      decide (UInt64.ofNat (u64At m x.epoch) < UInt64.ofNat (u64At m (x.validator + 120))) =
      decide (u64At m x.epoch < u64At m (x.validator + 120)) := by
    simp only [UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt hepo, Nat.mod_eq_of_lt hwit]
  rw [h1, h2, h3]

def entry (_ : Memory) (x : Args) : Prop :=
  x.validator % 8 = 0 ∧ x.epoch % 8 = 0 ∧ x.out % 8 = 0 ∧
  Fits x.validator 128 ∧ Fits x.epoch 8 ∧ Fits x.out 8 ∧
  Apart x.validator 128 x.out 8 ∧ Apart x.epoch 8 x.out 8

def readable (_ : Memory) (x : Args) (p : Address) : Prop :=
  Within x.validator 128 p ∨ Within x.epoch 8 p

def writable (_ : Memory) (x : Args) (p : Address) : Prop :=
  Within x.out 8 p

def result (m : Memory) (x : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧
  HoldsU64 m' x.out (if ref m x then 1 else 0)

def stackBound (isa : Isa) (_ : Memory) (_ : Args) : Nat :=
  match isa with
  | .x86_64 => 8
  | .arm64 => 0
  | .riscv64 => 0

def spec : Spec Args where
  name := "lantern_is_slashable_validator"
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

end Lantern.Reference.IsSlashableValidator
