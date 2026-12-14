import EthLib.Networking.ReqResp.Encoding
import LanternReference.Common
import LanternReference.CompressedLen

/-!
EthLib-backed reference and ISA-independent `Lantern.Contract.Spec` for
`lantern_max_message_size` (`docs/reference/networking.md`, `Role: L1`,
`EthLib.Networking.ReqResp.Encoding.maxMessageSize`).

Reads `MAX_PAYLOAD_SIZE` at `config + 336` (`CONFIG_MAX_PAYLOAD_SIZE`), calls
`lantern_compressed_len` (`32 + n + n // 6`), adds `1024`, and clamps from
below to `1048576` (`1 MiB`). If both additions fit in `u64`, writes the
result to `*out` and returns `LANTERN_OK` (`0`); otherwise leaves `out`
unchanged and returns `LANTERN_INVALID_OVERFLOW` (`4`).
-/
namespace Lantern.Reference.MaxMessageSize

open Lantern.Reference
open Lantern.Contract
open Lantern.Models
open EthLib.Base (ArithError)
open EthLib.Base.Uint64 (addChecked)
open EthLib.Networking.ReqResp

/-- Total byte size of `Config` (`CONFIG_SIZE` in `include/lantern.inc`). -/
def configSize : Nat := 1928

/-- Byte offset of `MAX_PAYLOAD_SIZE` in `Config` (`CONFIG_MAX_PAYLOAD_SIZE`). -/
def maxPayloadSizeOffset : Nat := 336

/-- Framing and encoding overhead added to `max_compressed_len(MAX_PAYLOAD_SIZE)`. -/
def framingOverhead : Nat := 1024

/-- Minimum message size (`1 MiB`). -/
def minMessageSize : Nat := 1048576

/-- ABI arguments for `lantern_max_message_size(config, out)`. -/
structure Args where
  config : Nat
  out : Nat
  deriving DecidableEq, Repr

/-- ABI pointer arguments in signature order. -/
def argsList (a : Args) : List Nat := [a.config, a.out]

/-- `32 + n + n / 6` (matching `CompressedLen.boundNat` and `EthLib.Networking.ReqResp.maxCompressedLen`). -/
abbrev boundNat (n : Nat) : Nat :=
  CompressedLen.boundNat n

/-- Framed message bound before clamping: `32 + n + n / 6 + 1024`. -/
def framedNat (n : Nat) : Nat :=
  boundNat n + framingOverhead

/-- Expected message size after clamping to at least `1048576`. -/
def sizeNat (n : Nat) : Nat :=
  max (framedNat n) minMessageSize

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

/-- `MAX_PAYLOAD_SIZE` read from `Config` at `configPtr + 336`. -/
def maxPayloadSizeAt (m : Memory) (configPtr : Nat) : Nat :=
  u64At m (configPtr + maxPayloadSizeOffset)

theorem maxPayloadSizeAt_lt (m : Memory) (configPtr : Nat) :
    maxPayloadSizeAt m configPtr < 2 ^ 64 :=
  u64At_lt m (configPtr + maxPayloadSizeOffset)

/-- EthLib-backed reference for `lantern_max_message_size(config)`:
returns `some (max (32 + n + n / 6 + 1024) 1048576)` when it fits in `UInt64`,
and `none` on overflow. -/
def ref (m : Memory) (configPtr : Nat) : Option Nat :=
  match EthLib.Networking.ReqResp.maxMessageSize (UInt64.ofNat (maxPayloadSizeAt m configPtr)) with
  | .ok v => some v.toNat
  | .error _ => none

private theorem ui64_max_toNat (x y : UInt64) : (max x y).toNat = max x.toNat y.toNat := by
  by_cases hle : x ≤ y
  · have hxy : x.toNat ≤ y.toNat := hle
    simp [Max.max, hle, hxy]
  · have hxy : ¬ (x.toNat ≤ y.toNat) := hle
    simp [Max.max, hle, hxy]

private theorem ref_aux (n : Nat) (hn : n < 2 ^ 64) :
    (match EthLib.Networking.ReqResp.maxMessageSize (UInt64.ofNat n) with
     | .ok v => some v.toNat
     | .error _ => none) =
      if framedNat n < 2 ^ 64 then some (sizeNat n) else none := by
  unfold EthLib.Networking.ReqResp.maxMessageSize
  have htoNat : (UInt64.ofNat n).toNat = n := UInt64.toNat_ofNat_of_lt' hn
  rw [CompressedLen.maxCompressedLen_eq_reference]
  unfold CompressedLen.reference CompressedLen.overflow
  rw [htoNat]
  by_cases h1 : boundNat n < 2 ^ 64
  · have hnot1 : ¬ (2 ^ 64 ≤ CompressedLen.boundNat n) := by
      change ¬ (2 ^ 64 ≤ boundNat n); omega
    simp only [hnot1, decide_false, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, addChecked]
    have hb_toNat : (UInt64.ofNat (CompressedLen.boundNat n)).toNat = boundNat n :=
      UInt64.toNat_ofNat_of_lt' h1
    have h1024 : (1024 : UInt64).toNat = 1024 := rfl
    rw [hb_toNat, h1024]
    by_cases h2 : boundNat n + 1024 < 2 ^ 64
    · have hf_lt : framedNat n < 2 ^ 64 := by unfold framedNat framingOverhead; exact h2
      simp only [h2, ↓reduceIte, hf_lt, pure, Except.pure]
      have hadd : (UInt64.ofNat (CompressedLen.boundNat n) + 1024).toNat = framedNat n := by
        rw [UInt64.toNat_add, hb_toNat, h1024, Nat.mod_eq_of_lt h2]
        rfl
      rw [ui64_max_toNat, hadd]
      rfl
    · have hnot2 : ¬ (framedNat n < 2 ^ 64) := by unfold framedNat framingOverhead; exact h2
      simp only [h2, ↓reduceIte, hnot2]
  · have hge1 : 2 ^ 64 ≤ CompressedLen.boundNat n := by
      change 2 ^ 64 ≤ boundNat n; omega
    have hnot2 : ¬ (framedNat n < 2 ^ 64) := by
      unfold framedNat framingOverhead; change ¬ (boundNat n + 1024 < 2 ^ 64); omega
    simp only [hge1, decide_true, ↓reduceIte, bind, Except.bind, hnot2]

theorem ref_eq_if (m : Memory) (configPtr : Nat) :
    ref m configPtr =
      if framedNat (maxPayloadSizeAt m configPtr) < 2 ^ 64 then
        some (sizeNat (maxPayloadSizeAt m configPtr))
      else
        none := by
  unfold ref
  exact ref_aux (maxPayloadSizeAt m configPtr) (maxPayloadSizeAt_lt m configPtr)

/-- Caller must:
- `config` is an 8-byte aligned, non-wrapping `CONFIG_SIZE` (`1928`) byte buffer.
- `out` is an 8-byte aligned, non-wrapping 8-byte `u64` output pointer.
- `config` and `out` are byte-disjoint (`Apart a.config configSize a.out 8`). -/
def entry (_m : Memory) (a : Args) : Prop :=
  a.config % 8 = 0 ∧ a.out % 8 = 0 ∧
  Fits a.config configSize ∧ Fits a.out 8 ∧
  Apart a.config configSize a.out 8

/-- Declared readable footprint: `CONFIG_SIZE` (`1928`) bytes at `config`. -/
def readable (_m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.config configSize p

/-- Declared writable footprint: 8 bytes at `out`. -/
def writable (_m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.out 8 p

/-- Reference postcondition:
- Non-overflow: returns `LANTERN_OK` (`0`) and stores `max (32 + n + n / 6 + 1024) 1048576` at `out`.
- Overflow: returns `LANTERN_INVALID_OVERFLOW` (`4`) and leaves `out` unchanged. -/
def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  ∃ v, v = ref m a.config ∧
    match v with
    | some val => status = Status.OK ∧ HoldsU64 m' a.out val
    | none => status = Status.INVALID_OVERFLOW ∧ SameBytes m m' a.out 8

theorem result_no_overflow {m : Memory} {a : Args} {status : Nat} {m' : Memory}
    (hlt : framedNat (maxPayloadSizeAt m a.config) < 2 ^ 64) :
    result m a status m' ↔
      status = Status.OK ∧ HoldsU64 m' a.out (sizeNat (maxPayloadSizeAt m a.config)) := by
  constructor
  · rintro ⟨v, rfl, hv⟩
    rw [ref_eq_if] at hv; simp only [hlt, ↓reduceIte] at hv
    exact hv
  · intro h
    refine ⟨ref m a.config, rfl, ?_⟩
    rw [ref_eq_if]; simp only [hlt, ↓reduceIte]
    exact h

theorem result_overflow {m : Memory} {a : Args} {status : Nat} {m' : Memory}
    (hge : 2 ^ 64 ≤ framedNat (maxPayloadSizeAt m a.config)) :
    result m a status m' ↔
      status = Status.INVALID_OVERFLOW ∧ SameBytes m m' a.out 8 := by
  have hnot : ¬ (framedNat (maxPayloadSizeAt m a.config) < 2 ^ 64) := by omega
  constructor
  · rintro ⟨v, rfl, hv⟩
    rw [ref_eq_if] at hv; simp only [hnot, ↓reduceIte] at hv
    exact hv
  · intro h
    refine ⟨ref m a.config, rfl, ?_⟩
    rw [ref_eq_if]; simp only [hnot, ↓reduceIte]
    exact h

/-- Documented total stack bound per ISA (`8` own + `8` callee on x86-64;
`32` own + `0` callee on ARM64 and RISC-V). -/
def stackBytes : Isa → Nat
  | .x86_64 => 16
  | .arm64 => 32
  | .riscv64 => 32

/-- ISA-independent contract for `lantern_max_message_size` (`ARCHITECTURE.md` section 8). -/
def spec : Spec Args where
  name := "lantern_max_message_size"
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
    (hlt : framedNat (maxPayloadSizeAt m a.config) < 2 ^ 64) :
    spec.result m a status m' ↔
      status = Status.OK ∧ HoldsU64 m' a.out (sizeNat (maxPayloadSizeAt m a.config)) := by
  dsimp only [spec]; exact result_no_overflow hlt

theorem spec_result_overflow {m : Memory} {a : Args} {status : Nat} {m' : Memory}
    (hge : 2 ^ 64 ≤ framedNat (maxPayloadSizeAt m a.config)) :
    spec.result m a status m' ↔
      status = Status.INVALID_OVERFLOW ∧ SameBytes m m' a.out 8 := by
  dsimp only [spec]; exact result_overflow hge

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a s m' _ _ hres
  dsimp only [spec] at hres
  by_cases hlt : framedNat (maxPayloadSizeAt m a.config) < 2 ^ 64
  · rw [result_no_overflow hlt] at hres
    rw [hres.1]
    decide
  · rw [result_overflow (by omega)] at hres
    rw [hres.1]
    decide

end Lantern.Reference.MaxMessageSize
