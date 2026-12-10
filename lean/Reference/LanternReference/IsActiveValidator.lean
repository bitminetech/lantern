import LanternReference.Common
import EthLib.Consensus.Accessors

/-!
EthLib-backed reference and ISA-independent contract for `lantern_is_active_validator`
(`docs/reference/helpers.md`, `EthLib.Consensus.isActiveValidator`).

Role: L1. Leaf function. Status `LANTERN_OK` (0) always.
Arguments: `(validator, epoch, out)` where `validator` points to a 128-byte `Validator`,
`epoch` points to an 8-byte `Uint64`, and `out` points to an 8-byte `Boolean` (`0` or `1`).
-/
namespace Lantern.Reference.IsActiveValidator

open Lantern.Reference Lantern.Contract Lantern.Models

/-- ABI arguments of `lantern_is_active_validator(validator, epoch, out)`. -/
structure Args where
  validator : Nat
  epoch : Nat
  out : Nat
  deriving Repr

/-- Extract the argument register list in core ABI order. -/
def argsList (a : Args) : List Nat := [a.validator, a.epoch, a.out]

private theorem readLE_lt (m : Memory) (a : Nat) : ∀ w, readLE m a w < 256 ^ w
  | 0 => by simp [readLE]
  | w + 1 => by
    have ih := readLE_lt m (a + 1) w
    have hb : (byteAt m a).toNat < 256 := (byteAt m a).toBitVec.isLt
    simp only [readLE, Nat.pow_succ]
    omega

theorem u64At_lt (m : Memory) (a : Nat) : u64At m a < 2 ^ 64 := by
  have h := readLE_lt m a 8
  simpa [u64At] using h

/-- Read a `Validator` value from memory at `a` into `EthLib.Consensus.Validator`. -/
def validatorAt (m : Memory) (a : Nat) : EthLib.Consensus.Validator where
  pubkey := ⟨Vector.ofFn fun i : Fin 48 => byteAt m (a + i.val)⟩
  withdrawalCredentials := Vector.ofFn fun i : Fin 32 => byteAt m (a + 48 + i.val)
  effectiveBalance := UInt64.ofNat (u64At m (a + 80))
  slashed := u8At m (a + 88) ≠ 0
  activationEligibilityEpoch := UInt64.ofNat (u64At m (a + 96))
  activationEpoch := UInt64.ofNat (u64At m (a + 104))
  exitEpoch := UInt64.ofNat (u64At m (a + 112))
  withdrawableEpoch := UInt64.ofNat (u64At m (a + 120))

/-- Read an `Epoch` (`Uint64`) from memory at `a`. -/
def epochAt (m : Memory) (a : Nat) : EthLib.Consensus.Epoch :=
  UInt64.ofNat (u64At m a)

/-- EthLib reference predicate: `EthLib.Consensus.isActiveValidator`. -/
def activeBool (m : Memory) (a : Args) : Bool :=
  EthLib.Consensus.isActiveValidator (validatorAt m a.validator) (epochAt m a.epoch)

private theorem uint64_ofNat_toNat_eq (n : Nat) (h : n < 2 ^ 64) :
    (UInt64.ofNat n).toNat = n := by
  simp [Nat.mod_eq_of_lt h]

private theorem uint64_le_iff {x y : UInt64} : x ≤ y ↔ x.toNat ≤ y.toNat := by
  rfl

private theorem uint64_lt_iff {x y : UInt64} : x < y ↔ x.toNat < y.toNat := by
  rfl

theorem activeBool_eq (m : Memory) (a : Args) :
    activeBool m a =
      decide (u64At m (a.validator + 104) ≤ u64At m a.epoch ∧
        u64At m a.epoch < u64At m (a.validator + 112)) := by
  unfold activeBool EthLib.Consensus.isActiveValidator validatorAt epochAt
  simp only [Bool.decide_and]
  have hAct : (UInt64.ofNat (u64At m (a.validator + 104))).toNat = u64At m (a.validator + 104) :=
    uint64_ofNat_toNat_eq _ (u64At_lt m _)
  have hEp : (UInt64.ofNat (u64At m a.epoch)).toNat = u64At m a.epoch :=
    uint64_ofNat_toNat_eq _ (u64At_lt m _)
  have hEx : (UInt64.ofNat (u64At m (a.validator + 112))).toNat = u64At m (a.validator + 112) :=
    uint64_ofNat_toNat_eq _ (u64At_lt m _)
  simp only [uint64_le_iff, uint64_lt_iff, hAct, hEp, hEx]

/-- Caller must:
- `validator` is an 8-byte aligned, non-wrapping 128-byte `Validator` buffer.
- `epoch` is an 8-byte aligned, non-wrapping 8-byte `Uint64` buffer.
- `out` is an 8-byte aligned, non-wrapping 8-byte `Boolean` output buffer.
- `out` is byte-disjoint from `validator` and `epoch`. -/
def entry (_m : Memory) (a : Args) : Prop :=
  a.validator % 8 = 0 ∧ Fits a.validator 128 ∧
  a.epoch % 8 = 0 ∧ Fits a.epoch 8 ∧
  a.out % 8 = 0 ∧ Fits a.out 8 ∧
  Apart a.out 8 a.validator 128 ∧ Apart a.out 8 a.epoch 8

/-- Declared readable footprint: the `validator` and `epoch` input buffers. -/
def readable (_m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.validator 128 p ∨ Within a.epoch 8 p

/-- Declared writable footprint: the 8-byte `out` buffer. -/
def writable (_m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.out 8 p

/-- Reference behaviour: always returns `LANTERN_OK` (0) and writes `1` or `0` (as u64)
matching `EthLib.Consensus.isActiveValidator`. -/
def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧ HoldsU64 m' a.out (if activeBool m a then 1 else 0)

/-- Function contract for `lantern_is_active_validator` (`ARCHITECTURE.md` section 8). -/
def spec : Spec Args where
  name := "lantern_is_active_validator"
  entry := entry
  readable := readable
  writable := writable
  state := fun _ _ _ => False
  result := result
  sufficient := fun _ _ => True
  secret := fun _ _ _ => False
  callees := []
  stackBound
    | .x86_64, _, _ => 8
    | .arm64, _, _ => 0
    | .riscv64, _, _ => 0

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a s m' _ _ h
  rw [h.1]
  decide

end Lantern.Reference.IsActiveValidator
