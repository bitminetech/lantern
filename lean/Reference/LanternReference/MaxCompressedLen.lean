import EthLib.Networking.ReqResp.Encoding
import LanternReference.Common
import LanternReference.CompressedLen

/-!
EthLib-backed reference and ISA-independent `Lantern.Contract.Spec` for
`lantern_max_compressed_len` (`docs/reference/networking.md`, `Role: L1`,
`EthLib.Networking.ReqResp.Encoding.maxCompressedLen`).

Calls `lantern_compressed_len(n)` (`32 + n + n // 6`). If the result fits in
`u64`, writes it to `*out` and returns `LANTERN_OK` (`0`); otherwise leaves
`out` unchanged and returns `LANTERN_INVALID_OVERFLOW` (`4`).
-/
namespace Lantern.Reference.MaxCompressedLen

open Lantern.Reference
open Lantern.Contract
open Lantern.Models

/-- ABI arguments for `lantern_max_compressed_len(n, out)`. -/
structure Args where
  n : Nat
  out : Nat
  deriving DecidableEq, Repr

/-- ABI pointer arguments in signature order. -/
def argsList (a : Args) : List Nat := [a.n, a.out]

/-- `32 + n + n / 6` (matching `CompressedLen.boundNat` and `EthLib.Networking.ReqResp.maxCompressedLen`). -/
abbrev boundNat (n : Nat) : Nat :=
  CompressedLen.boundNat n

theorem readLE_lt (m : Memory) (a : Nat) : ∀ w, readLE m a w < 256 ^ w
  | 0 => by simp [readLE]
  | w + 1 => by
    have h1 := readLE_lt m (a + 1) w
    have h2 : (byteAt m a).toNat < 256 := (m (addr a)).isLt
    simp only [readLE, Nat.pow_succ]
    omega

theorem u64At_lt (m : Memory) (a : Nat) : u64At m a < 2 ^ 64 := by
  have h := readLE_lt m a 8
  have e : (256 : Nat) ^ 8 = 2 ^ 64 := by decide
  rwa [e] at h

/-- EthLib-backed reference for `lantern_max_compressed_len(n)`:
returns `some (32 + n + n / 6)` when it fits in `UInt64`, and `none` on overflow. -/
def ref (m : Memory) (nPtr : Nat) : Option Nat :=
  match EthLib.Networking.ReqResp.maxCompressedLen (UInt64.ofNat (u64At m nPtr)) with
  | .ok v => some v.toNat
  | .error _ => none

theorem ref_eq_if (m : Memory) (nPtr : Nat) :
    ref m nPtr =
      if boundNat (u64At m nPtr) < 2 ^ 64 then
        some (boundNat (u64At m nPtr))
      else
        none := by
  unfold ref
  have hn_lt : u64At m nPtr < 2 ^ 64 := u64At_lt m nPtr
  have htoNat : (UInt64.ofNat (u64At m nPtr)).toNat = u64At m nPtr :=
    UInt64.toNat_ofNat_of_lt' hn_lt
  rw [CompressedLen.maxCompressedLen_eq_reference]
  unfold CompressedLen.reference CompressedLen.overflow
  rw [htoNat]
  by_cases hlt : boundNat (u64At m nPtr) < 2 ^ 64
  · have hnot : ¬ (2 ^ 64 ≤ CompressedLen.boundNat (u64At m nPtr)) := by
      change ¬ (2 ^ 64 ≤ boundNat (u64At m nPtr)); omega
    simp only [hlt, hnot, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact congrArg some (UInt64.toNat_ofNat_of_lt' hlt)
  · have hge : 2 ^ 64 ≤ CompressedLen.boundNat (u64At m nPtr) := by
      change 2 ^ 64 ≤ boundNat (u64At m nPtr); omega
    simp only [hlt, hge, decide_true, ↓reduceIte]

/-- Caller must:
- `n` is an 8-byte aligned, non-wrapping 8-byte `u64` input pointer.
- `out` is an 8-byte aligned, non-wrapping 8-byte `u64` output pointer.
- `n` and `out` are byte-disjoint (`Apart a.n 8 a.out 8`). -/
def entry (_m : Memory) (a : Args) : Prop :=
  a.n % 8 = 0 ∧ a.out % 8 = 0 ∧
  Fits a.n 8 ∧ Fits a.out 8 ∧
  Apart a.n 8 a.out 8

/-- Declared readable footprint: 8 bytes at `n`. -/
def readable (_m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.n 8 p

/-- Declared writable footprint: 8 bytes at `out`. -/
def writable (_m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.out 8 p

/-- Reference postcondition:
- Non-overflow: returns `LANTERN_OK` (`0`) and stores `32 + n + n / 6` at `out`.
- Overflow: returns `LANTERN_INVALID_OVERFLOW` (`4`) and leaves `out` unchanged. -/
def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  ∃ v, v = ref m a.n ∧
    match v with
    | some val => status = Status.OK ∧ HoldsU64 m' a.out val
    | none => status = Status.INVALID_OVERFLOW ∧ SameBytes m m' a.out 8

theorem result_no_overflow {m : Memory} {a : Args} {status : Nat} {m' : Memory}
    (hlt : boundNat (u64At m a.n) < 2 ^ 64) :
    result m a status m' ↔
      status = Status.OK ∧ HoldsU64 m' a.out (boundNat (u64At m a.n)) := by
  constructor
  · rintro ⟨v, rfl, hv⟩
    rw [ref_eq_if] at hv; simp only [hlt, ↓reduceIte] at hv
    exact hv
  · intro h
    refine ⟨ref m a.n, rfl, ?_⟩
    rw [ref_eq_if]; simp only [hlt, ↓reduceIte]
    exact h

theorem result_overflow {m : Memory} {a : Args} {status : Nat} {m' : Memory}
    (hge : 2 ^ 64 ≤ boundNat (u64At m a.n)) :
    result m a status m' ↔
      status = Status.INVALID_OVERFLOW ∧ SameBytes m m' a.out 8 := by
  have hnot : ¬ (boundNat (u64At m a.n) < 2 ^ 64) := by omega
  constructor
  · rintro ⟨v, rfl, hv⟩
    rw [ref_eq_if] at hv; simp only [hnot, ↓reduceIte] at hv
    exact hv
  · intro h
    refine ⟨ref m a.n, rfl, ?_⟩
    rw [ref_eq_if]; simp only [hnot, ↓reduceIte]
    exact h

/-- Documented total stack bound per ISA (`8` own + `8` callee on x86-64;
`32` own + `0` callee on ARM64 and RISC-V). -/
def stackBytes : Isa → Nat
  | .x86_64 => 16
  | .arm64 => 32
  | .riscv64 => 32

/-- ISA-independent contract for `lantern_max_compressed_len` (`ARCHITECTURE.md` section 8). -/
def spec : Spec Args where
  name := "lantern_max_compressed_len"
  entry := entry
  readable := readable
  writable := writable
  state _ _ _ := False
  resourceFootprint _ _ _ := False
  result := result
  sufficient _ _ := True
  secret _ _ _ := False
  callees := ["lantern_compressed_len"]
  effects _ _ _ effs := effs = []
  stackBound isa _ _ := stackBytes isa

theorem spec_result_no_overflow {m : Memory} {a : Args} {status : Nat} {m' : Memory}
    (hlt : boundNat (u64At m a.n) < 2 ^ 64) :
    spec.result m a status m' ↔
      status = Status.OK ∧ HoldsU64 m' a.out (boundNat (u64At m a.n)) := by
  dsimp only [spec]; exact result_no_overflow hlt

theorem spec_result_overflow {m : Memory} {a : Args} {status : Nat} {m' : Memory}
    (hge : 2 ^ 64 ≤ boundNat (u64At m a.n)) :
    spec.result m a status m' ↔
      status = Status.INVALID_OVERFLOW ∧ SameBytes m m' a.out 8 := by
  dsimp only [spec]; exact result_overflow hge

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a s m' _ _ hres
  dsimp only [spec] at hres
  by_cases hlt : boundNat (u64At m a.n) < 2 ^ 64
  · rw [result_no_overflow hlt] at hres
    rw [hres.1]
    decide
  · rw [result_overflow (by omega)] at hres
    rw [hres.1]
    decide

end Lantern.Reference.MaxCompressedLen
