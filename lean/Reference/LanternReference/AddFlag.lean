import EthLib.Consensus.Participation
import LanternReference.Common

/-!
EthLib-backed reference and ISA-independent contract for
`lantern_add_flag` (`docs/reference/helpers.md`, `EthLib.Consensus.addFlag`).

Role: L1. Leaf function (`<fork>.o`, altair..gloas × 2 presets). Status `LANTERN_OK` (0) always.
Arguments: `(flags, flag_index, out)` where `flags` points to a 1-byte `ParticipationFlags`,
`flag_index` points to an 8-byte `u64` below `8`, and `out` points to a 1-byte `ParticipationFlags`.
-/
namespace Lantern.Reference.AddFlag

open Lantern.Reference Lantern.Contract Lantern.Models

/-- ABI arguments of `lantern_add_flag(flags, flag_index, out)`. -/
structure Args where
  flags : Nat
  flag_index : Nat
  out : Nat
  deriving DecidableEq, Repr

/-- Extract the argument register list in core ABI order. -/
def argsList (a : Args) : List Nat := [a.flags, a.flag_index, a.out]

/-- Read a 1-byte `ParticipationFlags` value from memory at `a`. -/
def flagsAt (m : Memory) (a : Nat) : EthLib.Consensus.ParticipationFlags :=
  byteAt m a

/-- Read a 64-bit `flag_index` value from memory at `a`. -/
def flagIndexAt (m : Memory) (a : Nat) : UInt64 :=
  UInt64.ofNat (u64At m a)

/-- EthLib reference output byte: `EthLib.Consensus.addFlag flags flagIndex`. -/
def expectedFlags (m : Memory) (a : Args) : EthLib.Consensus.ParticipationFlags :=
  EthLib.Consensus.addFlag (flagsAt m a.flags) (flagIndexAt m a.flag_index)

theorem expectedFlags_eq (m : Memory) (a : Args) (hidx : u64At m a.flag_index < 8) :
    (expectedFlags m a).toBitVec = m (addr a.flags) ||| (1#8 <<< u64At m a.flag_index) := by
  unfold expectedFlags EthLib.Consensus.addFlag EthLib.Consensus.flagBit flagsAt flagIndexAt
  have hk : (UInt64.ofNat (u64At m a.flag_index)).toUInt8.toNat = u64At m a.flag_index := by
    change ((u64At m a.flag_index) % 2 ^ 64) % 2 ^ 8 = u64At m a.flag_index
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hbit : ((1 : UInt8) <<< (UInt64.ofNat (u64At m a.flag_index)).toUInt8).toBitVec =
      1#8 <<< u64At m a.flag_index := by
    apply BitVec.eq_of_toNat_eq
    change (1#8 <<< ((UInt64.ofNat (u64At m a.flag_index)).toUInt8.toNat % 8)).toNat =
      (1#8 <<< u64At m a.flag_index).toNat
    rw [hk, Nat.mod_eq_of_lt hidx]
  apply BitVec.eq_of_toNat_eq
  change ((byteAt m a.flags).toBitVec ||| ((1 : UInt8) <<< (UInt64.ofNat (u64At m a.flag_index)).toUInt8).toBitVec).toNat = _
  rw [hbit]
  rfl

/-- Caller must:
- `flags` points to a readable 1-byte `ParticipationFlags` buffer (`Fits flags 1`).
- `flag_index` points to a readable, 8-byte aligned, non-wrapping `u64` (`Fits flag_index 8`) with value below `8`.
- `out` points to a writable 1-byte `ParticipationFlags` buffer (`Fits out 1`),
  byte-disjoint from `flags` and `flag_index` (`Apart out 1 flags 1 ∧ Apart out 1 flag_index 8`). -/
def entry (m : Memory) (a : Args) : Prop :=
  Fits a.flags 1 ∧
  a.flag_index % 8 = 0 ∧ Fits a.flag_index 8 ∧ u64At m a.flag_index < 8 ∧
  Fits a.out 1 ∧
  Apart a.out 1 a.flags 1 ∧ Apart a.out 1 a.flag_index 8

/-- Declared readable footprint: the 1-byte `flags` buffer and 8-byte `flag_index` buffer. -/
def readable (_m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.flags 1 p ∨ Within a.flag_index 8 p

/-- Declared writable footprint: the 1-byte `out` buffer. -/
def writable (_m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.out 1 p

/-- Reference behaviour: always returns `LANTERN_OK` (`0`) and writes the 1-byte
`EthLib.Consensus.addFlag` result to `out`. -/
def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧ byteAt m' a.out = expectedFlags m a

/-- Function contract for `lantern_add_flag` (`ARCHITECTURE.md` section 8). -/
def spec : Spec Args where
  name := "lantern_add_flag"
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

end Lantern.Reference.AddFlag
