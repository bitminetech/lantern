import LanternReference.Common
import EthLib.Consensus.Participation

/-!
EthLib-backed reference and ISA-independent contract for `lantern_has_flag`
(`docs/reference/helpers.md`, `EthLib.Consensus.hasFlag`).

Role: L1. Leaf function (`<fork>.o`, altair..gloas × 2 presets). Status `LANTERN_OK` (0) always.
Arguments: `(flags, flag_index, out)` where `flags` points to a 1-byte `ParticipationFlags`
(`uint8`), `flag_index` points to an 8-byte `Uint64` (`< 8`), and `out` points to an 8-byte
`Boolean` (`0` or `1`).
-/
namespace Lantern.Reference.HasFlag

open Lantern.Reference Lantern.Contract Lantern.Models

/-- ABI arguments of `lantern_has_flag(flags, flag_index, out)`. -/
structure Args where
  flags : Nat
  flagIndex : Nat
  out : Nat
  deriving DecidableEq, Repr

/-- Extract the argument register list in core ABI order. -/
def argsList (a : Args) : List Nat := [a.flags, a.flagIndex, a.out]

/-- Read 1-byte `ParticipationFlags` (`UInt8`) from memory at `a`. -/
def flagsAt (m : Memory) (a : Nat) : EthLib.Consensus.ParticipationFlags :=
  byteAt m a

/-- Read `flag_index` (`Uint64`) from memory at `a`. -/
def flagIndexAt (m : Memory) (a : Nat) : UInt64 :=
  UInt64.ofNat (u64At m a)

/-- EthLib reference predicate: `EthLib.Consensus.hasFlag`. -/
def hasFlagBool (m : Memory) (a : Args) : Bool :=
  EthLib.Consensus.hasFlag (flagsAt m a.flags) (flagIndexAt m a.flagIndex)

private theorem u8_beq_eq {x y : UInt8} : (x == y) = decide (x.toBitVec = y.toBitVec) := by
  simp only [BEq.beq, decide_eq_decide]
  exact ⟨fun h => congrArg UInt8.toBitVec h, fun h => congrArg UInt8.ofBitVec h⟩

private theorem hasFlag_bit_eq (b : BitVec 8) (k : Nat) (hk : k < 8) :
    (((⟨b⟩ : UInt8) &&& (1 <<< UInt8.ofNat k) == (1 <<< UInt8.ofNat k))) =
      decide (((b.toNat >>> k) &&& 1) = 1) := by
  rw [u8_beq_eq]
  simp only [decide_eq_decide]
  have hmask : ((1 : UInt8) <<< UInt8.ofNat k).toBitVec = (1#8 <<< k) := by
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  change (b &&& ((1 : UInt8) <<< UInt8.ofNat k).toBitVec = ((1 : UInt8) <<< UInt8.ofNat k).toBitVec) ↔
    ((b.toNat >>> k) &&& 1) = 1
  rw [hmask]
  constructor
  · intro h
    have hbit := congrArg (fun x : BitVec 8 => x.getLsbD k) h
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, hk, decide_true,
      Nat.sub_self, Nat.lt_irrefl, decide_false, Bool.not_false, Bool.and_true,
      show (1#8 : BitVec 8).getLsbD 0 = true from rfl] at hbit
    have htb : b.toNat.testBit k = true := hbit
    have h0 : (b.toNat >>> k).testBit 0 = true := by
      simpa [Nat.testBit_shiftRight, Nat.add_zero] using htb
    rw [Nat.testBit_zero] at h0
    rw [Nat.and_one_is_mod]
    have hlt : (b.toNat >>> k) % 2 < 2 := Nat.mod_lt _ (by decide)
    revert h0; cases (b.toNat >>> k) % 2 <;> simp
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
    by_cases hik : i = k
    · subst hik
      simp only [Nat.sub_self, Nat.lt_irrefl, decide_false, Bool.not_false, Bool.and_true,
        show (1#8 : BitVec 8).getLsbD 0 = true from rfl]
      have hmod : (b.toNat >>> i) % 2 = 1 := by simpa [Nat.and_one_is_mod] using h
      have htb : b.toNat.testBit i = true := by
        rw [← Nat.add_zero i, ← Nat.testBit_shiftRight, Nat.testBit_zero, hmod]
        rfl
      exact htb
    · by_cases hle : k ≤ i
      · have h1 : (1#8 : BitVec 8).getLsbD (i - k) = false := by
          rcases (by omega : i - k = 1 ∨ i - k = 2 ∨ i - k = 3 ∨ i - k = 4 ∨
            i - k = 5 ∨ i - k = 6 ∨ i - k = 7) with
            hd | hd | hd | hd | hd | hd | hd <;> rw [hd] <;> rfl
        simp [h1]
      · simp [hle]

theorem hasFlagBool_eq (m : Memory) (a : Args) (hk : u64At m a.flagIndex < 8) :
    hasFlagBool m a = decide (((u8At m a.flags >>> u64At m a.flagIndex) &&& 1) = 1) := by
  unfold hasFlagBool EthLib.Consensus.hasFlag EthLib.Consensus.flagBit flagsAt flagIndexAt u8At byteAt
  have hto8 : (UInt64.ofNat (u64At m a.flagIndex)).toUInt8 = UInt8.ofNat (u64At m a.flagIndex) := by
    apply UInt8.eq_of_toBitVec_eq
    apply BitVec.eq_of_toNat_eq
    change ((u64At m a.flagIndex % 2 ^ 64) % 2 ^ 8) = u64At m a.flagIndex % 2 ^ 8
    rw [Nat.mod_eq_of_lt (by omega : u64At m a.flagIndex < 2 ^ 64)]
  rw [hto8]
  exact hasFlag_bit_eq (m (addr a.flags)) (u64At m a.flagIndex) hk

/-- Caller must:
- `flags` is a non-wrapping 1-byte `ParticipationFlags` (`uint8`) buffer.
- `flagIndex` is an 8-byte aligned, non-wrapping 8-byte `u64` buffer holding a value `< 8`.
- `out` is an 8-byte aligned, non-wrapping 8-byte `Boolean` output buffer.
- `out` is byte-disjoint from `flags` and `flagIndex`. -/
def entry (m : Memory) (a : Args) : Prop :=
  Fits a.flags 1 ∧
  a.flagIndex % 8 = 0 ∧ Fits a.flagIndex 8 ∧ u64At m a.flagIndex < 8 ∧
  a.out % 8 = 0 ∧ Fits a.out 8 ∧
  Apart a.out 8 a.flags 1 ∧ Apart a.out 8 a.flagIndex 8

/-- Declared readable footprint: the 1-byte `flags` and 8-byte `flagIndex` input buffers. -/
def readable (_m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.flags 1 p ∨ Within a.flagIndex 8 p

/-- Declared writable footprint: the 8-byte `out` buffer. -/
def writable (_m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.out 8 p

/-- Reference behaviour: always returns `LANTERN_OK` (0) and writes `1` or `0` (as u64)
matching `EthLib.Consensus.hasFlag`. -/
def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧ HoldsU64 m' a.out (if hasFlagBool m a then 1 else 0)

/-- Function contract for `lantern_has_flag` (`ARCHITECTURE.md` section 8). -/
def spec : Spec Args where
  name := "lantern_has_flag"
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

end Lantern.Reference.HasFlag
