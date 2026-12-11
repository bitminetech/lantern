import EthLib.Base.Proofs.BitVec.Popcount
import EthLib.Serialization.Ssz.Packing
import LanternReference.Common

/-!
EthLib-backed reference and ISA-independent `Lantern.Contract.Spec` for
`lantern_get_set_bit_count` (`docs/reference/block-processing.md`, `Role: L1`).

Counts the number of set (`1`) bits in the first `u64At m a.length` bits of the
packed SSZ bit vector at `a.bits` (bit `i` is bit `i % 8` of byte `a.bits + i / 8`,
matching `EthLib.Serialization.Ssz.packBits`), expressed via
`EthLib.Base.BitVec.toNat_cpop_eq_sum` (`BitVec.cpop`).
-/
namespace Lantern.Reference.GetSetBitCount

open Lantern.Reference
open Lantern.Contract
open Lantern.Models
open Finset

/-- ABI arguments of `lantern_get_set_bit_count(bits, length, out)`. -/
structure Args where
  bits : Nat
  length : Nat
  out : Nat
  deriving DecidableEq, Repr

/-- Pointer arguments in core ABI order (`bits`, `length`, `out`). -/
def argsList (a : Args) : List Nat := [a.bits, a.length, a.out]

/-- Number of bytes needed to store `n` packed bits (`ceil(n / 8)`). -/
def byteLen (n : Nat) : Nat := (n + 7) / 8

/-- Read the first `n` packed bits from memory at `bitsPtr` into a `BitVec n`,
where bit `i` is bit `i % 8` of byte `bitsPtr + i / 8`. -/
def bitsVec (m : Memory) (bitsPtr : Nat) : (n : Nat) → BitVec n
  | 0 => 0#0
  | n + 1 =>
    BitVec.cons ((m (addr (bitsPtr + n / 8))).getLsbD (n % 8)) (bitsVec m bitsPtr n)

theorem bitsVec_getLsbD (m : Memory) (bitsPtr : Nat) :
    ∀ n i, i < n → (bitsVec m bitsPtr n).getLsbD i = (m (addr (bitsPtr + i / 8))).getLsbD (i % 8)
  | 0, _, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, i, hi => by
    unfold bitsVec
    rw [BitVec.getLsbD_cons]
    by_cases heq : i = n
    · subst heq; simp
    · have hlt : i < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) heq
      simp [heq, bitsVec_getLsbD m bitsPtr n i hlt]

/-- EthLib-backed reference set-bit count (`BitVec.cpop.toNat`). -/
def setBitCount (m : Memory) (bitsPtr n : Nat) : Nat :=
  (bitsVec m bitsPtr n).cpop.toNat

theorem setBitCount_eq_sum (m : Memory) (bitsPtr n : Nat) :
    setBitCount m bitsPtr n =
      ∑ i ∈ range n, ((m (addr (bitsPtr + i / 8))).getLsbD (i % 8)).toNat := by
  unfold setBitCount
  rw [EthLib.Base.BitVec.toNat_cpop_eq_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [bitsVec_getLsbD m bitsPtr n i (mem_range.mp hi)]

@[simp]
theorem setBitCount_zero (m : Memory) (bitsPtr : Nat) :
    setBitCount m bitsPtr 0 = 0 := by
  rw [setBitCount_eq_sum, range_zero, sum_empty]

theorem setBitCount_succ (m : Memory) (bitsPtr n : Nat) :
    setBitCount m bitsPtr (n + 1) =
      setBitCount m bitsPtr n + ((m (addr (bitsPtr + n / 8))).getLsbD (n % 8)).toNat := by
  rw [setBitCount_eq_sum, setBitCount_eq_sum, sum_range_succ]

theorem setBitCount_le (m : Memory) (bitsPtr n : Nat) :
    setBitCount m bitsPtr n ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [setBitCount_succ]
    cases (m (addr (bitsPtr + n / 8))).getLsbD (n % 8) <;> simp <;> omega

theorem readLE_lt (m : Memory) (a : Nat) : ∀ w, readLE m a w < 256 ^ w
  | 0 => by simp [readLE]
  | w + 1 => by
    have ih := readLE_lt m (a + 1) w
    have hb : (byteAt m a).toNat < 256 := (m (addr a)).isLt
    simp only [readLE, Nat.pow_succ]
    omega

theorem u64At_lt (m : Memory) (a : Nat) : u64At m a < 2 ^ 64 := by
  have h := readLE_lt m a 8
  have e : (256 : Nat) ^ 8 = 2 ^ 64 := by decide
  rwa [e] at h

theorem bit_lt_byteLen {i n : Nat} (hi : i < n) : i / 8 < byteLen n := by
  unfold byteLen
  omega

/-- Caller must:
- `length` points to a readable, 8-byte aligned, non-wrapping `u64` (`Fits length 8`)
  with bit count `n = u64At m length < 2^63`.
- `bits` points to a readable, non-wrapping buffer of `byteLen n = (n + 7) / 8` bytes.
- `out` points to a writable, 8-byte aligned, non-wrapping `u64` (`Fits out 8`),
  byte-disjoint from both `bits` and `length`. -/
def entry (m : Memory) (a : Args) : Prop :=
  a.length % 8 = 0 ∧ Fits a.length 8 ∧
  u64At m a.length < 2 ^ 63 ∧
  Fits a.bits (byteLen (u64At m a.length)) ∧
  a.out % 8 = 0 ∧ Fits a.out 8 ∧
  Apart a.out 8 a.bits (byteLen (u64At m a.length)) ∧
  Apart a.out 8 a.length 8

/-- Declared readable footprint: the `byteLen (u64At m a.length)` bytes at `bits`
and the 8-byte `u64` at `length`. -/
def readable (m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.bits (byteLen (u64At m a.length)) p ∨ Within a.length 8 p

/-- Declared writable footprint: the 8-byte `out` buffer. -/
def writable (_m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.out 8 p

/-- Reference behaviour: always returns `LANTERN_OK` (`0`) and writes
`setBitCount m a.bits (u64At m a.length)` as a `u64` to `out`. -/
def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧ HoldsU64 m' a.out (setBitCount m a.bits (u64At m a.length))

/-- Documented stack bound per ISA (`docs/reference/block-processing.md`). -/
def stackBytes : Isa → Nat
  | .x86_64 => 8
  | .arm64 => 0
  | .riscv64 => 0

/-- ISA-independent contract for `lantern_get_set_bit_count`. -/
def spec : Spec Args where
  name := "lantern_get_set_bit_count"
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
  stackBound isa _ _ := stackBytes isa

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a s m' _ _ hres
  rw [hres.1]
  decide

end Lantern.Reference.GetSetBitCount
