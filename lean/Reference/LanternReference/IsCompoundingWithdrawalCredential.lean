import EthLib.Consensus.Credentials
import LanternReference.Common

/-!
ISA-independent specification for `lantern_is_compounding_withdrawal_credential`
(`docs/reference/helpers.md`, `EthLib.Consensus.isCompoundingWithdrawalCredential`).

Role: L1. Leaf function. Status `LANTERN_OK` (0) always.
Arguments: `(withdrawal_credentials, out)` where `withdrawal_credentials` points to a
32-byte `Bytes32` and `out` points to an 8-byte `Boolean` (`0` or `1`).
-/
namespace Lantern.Reference.IsCompoundingWithdrawalCredential

open Lantern.Reference Lantern.Contract Lantern.Models

/-- ABI arguments of `lantern_is_compounding_withdrawal_credential(withdrawal_credentials, out)`. -/
structure Args where
  withdrawal_credentials : Nat
  out : Nat
  deriving Repr

/-- Extract the argument register list in core ABI order. -/
def argsList (a : Args) : List Nat := [a.withdrawal_credentials, a.out]

/-- Read a `Bytes32` value from memory at `a` into `EthLib.Base.Bytes32`. -/
def credentialsAt (m : Memory) (a : Nat) : EthLib.Base.Bytes32 :=
  Vector.ofFn fun i : Fin 32 => byteAt m (a + i.val)

/-- EthLib reference predicate: `EthLib.Consensus.isCompoundingWithdrawalCredential`. -/
def isCompoundingBool (m : Memory) (a : Args) : Bool :=
  EthLib.Consensus.isCompoundingWithdrawalCredential
    (credentialsAt m a.withdrawal_credentials)

theorem isCompoundingBool_eq (m : Memory) (a : Args) :
    isCompoundingBool m a = decide (m (addr a.withdrawal_credentials) = 0x02#8) := by
  unfold isCompoundingBool EthLib.Consensus.isCompoundingWithdrawalCredential credentialsAt
    EthLib.Consensus.COMPOUNDING_WITHDRAWAL_PREFIX
  simp only [Vector.getElem_ofFn, Nat.add_zero, byteAt]
  have hpref : (#v[(0x02 : UInt8)] : Vector UInt8 1)[0] = (0x02 : UInt8) := rfl
  rw [hpref]
  cases h : decide (m (addr a.withdrawal_credentials) = 0x02#8)
  · have hne : m (addr a.withdrawal_credentials) ≠ 0x02#8 := of_decide_eq_false h
    simp only [beq_eq_false_iff_ne, ne_eq]
    intro heq
    exact hne (congrArg UInt8.toBitVec heq)
  · have heq : m (addr a.withdrawal_credentials) = 0x02#8 := of_decide_eq_true h
    simp only [beq_iff_eq]
    exact UInt8.eq_of_toBitVec_eq heq

/-- Caller must:
- `withdrawal_credentials` is an 8-byte aligned, non-wrapping 32-byte `Bytes32` buffer.
- `out` is an 8-byte aligned, non-wrapping 8-byte `Boolean` output buffer.
- `out` is byte-disjoint from `withdrawal_credentials`. -/
def entry (_m : Memory) (a : Args) : Prop :=
  a.withdrawal_credentials % 8 = 0 ∧ Fits a.withdrawal_credentials 32 ∧
  a.out % 8 = 0 ∧ Fits a.out 8 ∧
  Apart a.out 8 a.withdrawal_credentials 32

/-- Declared readable footprint: the 32-byte `withdrawal_credentials` input buffer. -/
def readable (_m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.withdrawal_credentials 32 p

/-- Declared writable footprint: the 8-byte `out` buffer. -/
def writable (_m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.out 8 p

/-- Reference behaviour: always returns `LANTERN_OK` (0) and writes `1` or `0` (as u64)
matching `EthLib.Consensus.isCompoundingWithdrawalCredential`. -/
def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧ HoldsU64 m' a.out (if isCompoundingBool m a then 1 else 0)

/-- Function contract for `lantern_is_compounding_withdrawal_credential` (`ARCHITECTURE.md` section 8). -/
def spec : Spec Args where
  name := "lantern_is_compounding_withdrawal_credential"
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

end Lantern.Reference.IsCompoundingWithdrawalCredential
