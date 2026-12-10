import LanternReference.Common
import EthLib.Consensus.Credentials

/-!
EthLib-backed reference and ISA-independent contract for
`lantern_has_eth1_withdrawal_credential` (`docs/reference/block-processing.md`,
`EthLib.Consensus.hasEth1WithdrawalCredential`).

Role: L1. Leaf function (`<fork>.o`, capella..gloas × 2 presets). Status `LANTERN_OK` (0) always.
Arguments: `(validator, out)` where `validator` points to a 128-byte `Validator`,
and `out` points to an 8-byte `Boolean` (`0` or `1`).
-/
namespace Lantern.Reference.HasEth1WithdrawalCredential

open Lantern.Reference Lantern.Contract Lantern.Models

/-- ABI arguments of `lantern_has_eth1_withdrawal_credential(validator, out)`. -/
structure Args where
  validator : Nat
  out : Nat
  deriving DecidableEq, Repr

/-- Extract the argument register list in core ABI order. -/
def argsList (a : Args) : List Nat := [a.validator, a.out]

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

/-- EthLib reference predicate: `EthLib.Consensus.hasEth1WithdrawalCredential`. -/
def hasEth1Bool (m : Memory) (a : Args) : Bool :=
  EthLib.Consensus.hasEth1WithdrawalCredential (validatorAt m a.validator)

theorem hasEth1Bool_eq (m : Memory) (a : Args) :
    hasEth1Bool m a = decide (m (addr (a.validator + 48)) = 0x01#8) := by
  unfold hasEth1Bool EthLib.Consensus.hasEth1WithdrawalCredential validatorAt
  have h0 : (Vector.ofFn fun i : Fin 32 => byteAt m (a.validator + 48 + i.val))[0] =
      byteAt m (a.validator + 48) := by
    simp [byteAt]
  have h1 : EthLib.Consensus.ETH1_ADDRESS_WITHDRAWAL_PREFIX[0] = (0x01 : UInt8) := rfl
  rw [h0, h1]
  change (byteAt m (a.validator + 48) == (⟨0x01#8⟩ : UInt8)) = _
  simp only [BEq.beq, decide_eq_decide]
  exact ⟨fun h => congrArg UInt8.toBitVec h, fun h => congrArg UInt8.ofBitVec h⟩

/-- Caller must:
- `validator` is an 8-byte aligned, non-wrapping 128-byte `Validator` buffer.
- `out` is an 8-byte aligned, non-wrapping 8-byte `Boolean` output buffer.
- `out` is byte-disjoint from `validator`. -/
def entry (_m : Memory) (a : Args) : Prop :=
  a.validator % 8 = 0 ∧ Fits a.validator 128 ∧
  a.out % 8 = 0 ∧ Fits a.out 8 ∧
  Apart a.out 8 a.validator 128

/-- Declared readable footprint: the 128-byte `validator` input buffer. -/
def readable (_m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.validator 128 p

/-- Declared writable footprint: the 8-byte `out` buffer. -/
def writable (_m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.out 8 p

/-- Reference behaviour: always returns `LANTERN_OK` (0) and writes `1` or `0` (as u64)
matching `EthLib.Consensus.hasEth1WithdrawalCredential`. -/
def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧ HoldsU64 m' a.out (if hasEth1Bool m a then 1 else 0)

/-- Function contract for `lantern_has_eth1_withdrawal_credential` (`ARCHITECTURE.md` section 8). -/
def spec : Spec Args where
  name := "lantern_has_eth1_withdrawal_credential"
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

end Lantern.Reference.HasEth1WithdrawalCredential
