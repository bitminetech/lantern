import EthLib.Consensus.Time
import LanternReference.Common

/-!
EthLib-backed reference and ISA-independent `Lantern.Contract.Spec` for
`lantern_compute_time_at_slot` (`docs/reference/block-processing.md`, `Role: L1`,
`ARCHITECTURE.md` sections 3, 6, 8).

Computes `(secondsToMilliseconds genesis_time + slot * config.SLOT_DURATION_MS) / 1000`
using `EthLib.Consensus.computeTimeAtSlot`, writing the result to `out` and returning
`Status.OK` (`0`), or returning `Status.INVALID_OVERFLOW` (`4`) without modifying `out`
when the millisecond computation leaves the 64-bit unsigned range.
-/
namespace Lantern.Reference.ComputeTimeAtSlot

open Lantern.Reference
open Lantern.Contract
open Lantern.Models

/-- Byte offset of `SLOT_DURATION_MS` in `Config` (`include/lantern.inc`). -/
def CONFIG_SLOT_DURATION_MS : Nat := 120

/-- Total byte size of `Config` (`CONFIG_SIZE` in `include/lantern.inc`). -/
def CONFIG_SIZE : Nat := 1928

/-- ABI pointer arguments for `lantern_compute_time_at_slot(genesis_time, slot, config, out)`. -/
structure Args where
  genesisTime : Nat
  slot : Nat
  config : Nat
  out : Nat
  deriving DecidableEq, Repr

/-- Core ABI pointer arguments in signature order. -/
def argsList (a : Args) : List Nat := [a.genesisTime, a.slot, a.config, a.out]

private theorem readLE_lt (m : Memory) (a : Nat) : ∀ w, readLE m a w < 256 ^ w
  | 0 => by simp [readLE]
  | w + 1 => by
    have ih := readLE_lt m (a + 1) w
    have hb : (byteAt m a).toNat < 256 := (byteAt m a).toBitVec.isLt
    simp only [readLE, Nat.pow_succ]
    omega

theorem u64At_lt (m : Memory) (a : Nat) : u64At m a < 2 ^ 64 := by
  have h := readLE_lt m a 8
  have e : (256 : Nat) ^ 8 = 2 ^ 64 := by decide
  rwa [e] at h

private theorem uint64_ofNat_toNat {x : Nat} (hx : x < 2 ^ 64) :
    (UInt64.ofNat x).toNat = x :=
  UInt64.toNat_ofNat_of_lt' hx

/-- `genesis_time` read as a `u64` at `a.genesisTime`. -/
def genesisTimeVal (m : Memory) (a : Args) : Nat :=
  u64At m a.genesisTime

/-- `slot` read as a `u64` at `a.slot`. -/
def slotVal (m : Memory) (a : Args) : Nat :=
  u64At m a.slot

/-- `config.SLOT_DURATION_MS` read as a `u64` at `a.config + 120`. -/
def slotDurationMs (m : Memory) (a : Args) : Nat :=
  u64At m (a.config + CONFIG_SLOT_DURATION_MS)

/-- Saturated `seconds_to_milliseconds` over `Nat`. -/
def genesisTimeMsVal (g : Nat) : Nat :=
  if g * 1000 < 2 ^ 64 then g * 1000 else 2 ^ 64 - 1

theorem genesisTimeMsVal_lt (g : Nat) : genesisTimeMsVal g < 2 ^ 64 := by
  unfold genesisTimeMsVal
  split <;> omega

/-- Construct an `EthLib.Consensus.Config` carrying `SLOT_DURATION_MS` from `config`. -/
def configAt (m : Memory) (a : Args) : EthLib.Consensus.Config :=
  { EthLib.Consensus.Config.mainnet with
    SLOT_DURATION_MS := UInt64.ofNat (slotDurationMs m a) }

private theorem configAt_slotDurationMs (m : Memory) (a : Args) :
    (configAt m a).SLOT_DURATION_MS = UInt64.ofNat (slotDurationMs m a) := by
  unfold configAt; rfl

/-- EthLib-backed reference for `lantern_compute_time_at_slot`. -/
def ref (m : Memory) (a : Args) : Except EthLib.Base.ArithError Nat :=
  (EthLib.Consensus.computeTimeAtSlot (configAt m a)
    (UInt64.ofNat (genesisTimeVal m a)) (UInt64.ofNat (slotVal m a))).map UInt64.toNat

theorem secondsToMilliseconds_toNat {g : Nat} (hg : g < 2 ^ 64) :
    (EthLib.Consensus.secondsToMilliseconds (UInt64.ofNat g)).toNat = genesisTimeMsVal g := by
  unfold EthLib.Consensus.secondsToMilliseconds genesisTimeMsVal
  have hgMod : (UInt64.ofNat g).toNat = g := uint64_ofNat_toNat hg
  have hmax : EthLib.Consensus.UINT64_MAX.toNat = 2 ^ 64 - 1 := by
    unfold EthLib.Consensus.UINT64_MAX
    exact uint64_ofNat_toNat (by omega)
  have h1000 : (1000 : UInt64).toNat = 1000 := rfl
  have hdiv : (EthLib.Consensus.UINT64_MAX / 1000).toNat = (2 ^ 64 - 1) / 1000 := by
    rw [UInt64.toNat_div, hmax, h1000]
  have hlt_iff : (EthLib.Consensus.UINT64_MAX / 1000 < UInt64.ofNat g) ↔ ¬(g * 1000 < 2 ^ 64) := by
    change (EthLib.Consensus.UINT64_MAX / 1000).toNat < (UInt64.ofNat g).toNat ↔ ¬(g * 1000 < 2 ^ 64)
    rw [hdiv, hgMod]
    omega
  by_cases hc : g * 1000 < 2 ^ 64
  · have hnot : ¬(EthLib.Consensus.UINT64_MAX / 1000 < UInt64.ofNat g) := fun h => by
      have := hlt_iff.mp h; contradiction
    rw [ite_eq_right hnot, ite_eq_left hc]
    rw [UInt64.toNat_mul, hgMod, h1000, Nat.mod_eq_of_lt hc]
  · have hpos : EthLib.Consensus.UINT64_MAX / 1000 < UInt64.ofNat g := hlt_iff.mpr hc
    rw [ite_eq_left hpos, ite_eq_right hc, hmax]

theorem ref_eq_ok {m : Memory} {a : Args}
    (hmul : slotVal m a * slotDurationMs m a < 2 ^ 64)
    (hadd : genesisTimeMsVal (genesisTimeVal m a) + slotVal m a * slotDurationMs m a < 2 ^ 64) :
    ref m a = .ok ((genesisTimeMsVal (genesisTimeVal m a) + slotVal m a * slotDurationMs m a) / 1000) := by
  have hg : genesisTimeVal m a < 2 ^ 64 := u64At_lt m _
  have hs : slotVal m a < 2 ^ 64 := u64At_lt m _
  have hd : slotDurationMs m a < 2 ^ 64 := u64At_lt m _
  have hsMod : (UInt64.ofNat (slotVal m a)).toNat = slotVal m a := uint64_ofNat_toNat hs
  have hdMod : (UInt64.ofNat (slotDurationMs m a)).toNat = slotDurationMs m a :=
    uint64_ofNat_toNat hd
  have hgms := secondsToMilliseconds_toNat hg
  let gmsU := EthLib.Consensus.secondsToMilliseconds (UInt64.ofNat (genesisTimeVal m a))
  let sU := UInt64.ofNat (slotVal m a)
  let dU := UInt64.ofNat (slotDurationMs m a)
  have hmul_ok : EthLib.Base.Uint64.mulChecked sU dU = .ok (sU * dU) := by
    simp [EthLib.Base.Uint64.mulChecked, sU, dU, hsMod, hdMod, hmul]
  have hprodMod : (sU * dU).toNat = slotVal m a * slotDurationMs m a := by
    rw [UInt64.toNat_mul, hsMod, hdMod, Nat.mod_eq_of_lt hmul]
  have hadd_ok : EthLib.Base.Uint64.addChecked gmsU (sU * dU) = .ok (gmsU + sU * dU) := by
    simp [EthLib.Base.Uint64.addChecked, gmsU, hgms, hprodMod, hadd]
  have hsumMod : (gmsU + sU * dU).toNat =
      genesisTimeMsVal (genesisTimeVal m a) + slotVal m a * slotDurationMs m a := by
    rw [UInt64.toNat_add, hgms, hprodMod, Nat.mod_eq_of_lt hadd]
  have hdivMod : (EthLib.Consensus.millisecondsToSeconds (gmsU + sU * dU)).toNat =
      (genesisTimeMsVal (genesisTimeVal m a) + slotVal m a * slotDurationMs m a) / 1000 := by
    unfold EthLib.Consensus.millisecondsToSeconds
    have h1000 : (1000 : UInt64).toNat = 1000 := rfl
    rw [UInt64.toNat_div, hsumMod, h1000]
  unfold ref EthLib.Consensus.computeTimeAtSlot EthLib.Consensus.computeTimeAtSlotMs
  rw [configAt_slotDurationMs]
  change Except.map UInt64.toNat
    ((EthLib.Base.Uint64.mulChecked sU dU >>= fun p =>
      EthLib.Base.Uint64.addChecked gmsU p) >>= fun t =>
      pure (EthLib.Consensus.millisecondsToSeconds t)) = _
  rw [hmul_ok]
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, hadd_ok, Except.map]
  rw [hdivMod]

theorem ref_eq_overflow {m : Memory} {a : Args}
    (hov : 2 ^ 64 ≤ slotVal m a * slotDurationMs m a ∨
      2 ^ 64 ≤ genesisTimeMsVal (genesisTimeVal m a) + slotVal m a * slotDurationMs m a) :
    ref m a = .error .overflow := by
  have hg : genesisTimeVal m a < 2 ^ 64 := u64At_lt m _
  have hs : slotVal m a < 2 ^ 64 := u64At_lt m _
  have hd : slotDurationMs m a < 2 ^ 64 := u64At_lt m _
  have hsMod : (UInt64.ofNat (slotVal m a)).toNat = slotVal m a := uint64_ofNat_toNat hs
  have hdMod : (UInt64.ofNat (slotDurationMs m a)).toNat = slotDurationMs m a :=
    uint64_ofNat_toNat hd
  have hgms := secondsToMilliseconds_toNat hg
  let gmsU := EthLib.Consensus.secondsToMilliseconds (UInt64.ofNat (genesisTimeVal m a))
  let sU := UInt64.ofNat (slotVal m a)
  let dU := UInt64.ofNat (slotDurationMs m a)
  unfold ref EthLib.Consensus.computeTimeAtSlot EthLib.Consensus.computeTimeAtSlotMs
  rw [configAt_slotDurationMs]
  change Except.map UInt64.toNat
    ((EthLib.Base.Uint64.mulChecked sU dU >>= fun p =>
      EthLib.Base.Uint64.addChecked gmsU p) >>= fun t =>
      pure (EthLib.Consensus.millisecondsToSeconds t)) = _
  by_cases hmul : slotVal m a * slotDurationMs m a < 2 ^ 64
  · have hadd : ¬(genesisTimeMsVal (genesisTimeVal m a) + slotVal m a * slotDurationMs m a < 2 ^ 64) := by
      omega
    have hmul_ok : EthLib.Base.Uint64.mulChecked sU dU = .ok (sU * dU) := by
      simp [EthLib.Base.Uint64.mulChecked, sU, dU, hsMod, hdMod, hmul]
    have hprodMod : (sU * dU).toNat = slotVal m a * slotDurationMs m a := by
      rw [UInt64.toNat_mul, hsMod, hdMod, Nat.mod_eq_of_lt hmul]
    have hadd_err : EthLib.Base.Uint64.addChecked gmsU (sU * dU) = .error .overflow := by
      simp [EthLib.Base.Uint64.addChecked, gmsU, hgms, hprodMod, hadd]
    rw [hmul_ok]
    simp [Bind.bind, Except.bind, hadd_err, Except.map]
  · have hmul_err : EthLib.Base.Uint64.mulChecked sU dU = .error .overflow := by
      simp [EthLib.Base.Uint64.mulChecked, sU, dU, hsMod, hdMod, hmul]
    rw [hmul_err]
    rfl

/-- Caller entry conditions (`docs/reference/block-processing.md`):
- `genesis_time` is an 8-byte aligned, non-wrapping `u64` buffer (8 bytes).
- `slot` is an 8-byte aligned, non-wrapping `u64` buffer (8 bytes).
- `config` is an 8-byte aligned, non-wrapping `Config` buffer (`CONFIG_SIZE = 1928` bytes).
- `out` is an 8-byte aligned, non-wrapping `u64` output buffer (8 bytes).
- Writable `out` is byte-disjoint from `genesis_time`, `slot`, and `config`. -/
def entry (_m : Memory) (a : Args) : Prop :=
  a.genesisTime % 8 = 0 ∧ Fits a.genesisTime 8 ∧
  a.slot % 8 = 0 ∧ Fits a.slot 8 ∧
  a.config % 8 = 0 ∧ Fits a.config CONFIG_SIZE ∧
  a.out % 8 = 0 ∧ Fits a.out 8 ∧
  Apart a.genesisTime 8 a.out 8 ∧
  Apart a.slot 8 a.out 8 ∧
  Apart a.config CONFIG_SIZE a.out 8

def readable (_m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.genesisTime 8 p ∨ Within a.slot 8 p ∨ Within a.config CONFIG_SIZE p

def writable (_m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.out 8 p

def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  match ref m a with
  | .ok outVal => status = Status.OK ∧ HoldsU64 m' a.out outVal
  | .error .overflow => status = Status.INVALID_OVERFLOW
  | .error _ => False

theorem result_ok {m : Memory} {a : Args} {status : Nat} {m' : Memory}
    (hmul : slotVal m a * slotDurationMs m a < 2 ^ 64)
    (hadd : genesisTimeMsVal (genesisTimeVal m a) + slotVal m a * slotDurationMs m a < 2 ^ 64) :
    result m a status m' ↔
      status = Status.OK ∧
      HoldsU64 m' a.out ((genesisTimeMsVal (genesisTimeVal m a) + slotVal m a * slotDurationMs m a) / 1000) := by
  unfold result
  rw [ref_eq_ok hmul hadd]

theorem result_overflow {m : Memory} {a : Args} {status : Nat} {m' : Memory}
    (hov : 2 ^ 64 ≤ slotVal m a * slotDurationMs m a ∨
      2 ^ 64 ≤ genesisTimeMsVal (genesisTimeVal m a) + slotVal m a * slotDurationMs m a) :
    result m a status m' ↔ status = Status.INVALID_OVERFLOW := by
  unfold result
  rw [ref_eq_overflow hov]

/-- Documented stack bound per ISA (`docs/reference/block-processing.md`). -/
def stackBytes : Isa → Nat
  | .x86_64 => 8
  | .arm64 => 0
  | .riscv64 => 0

/-- ISA-independent contract for `lantern_compute_time_at_slot`. -/
def spec : Spec Args where
  name := "lantern_compute_time_at_slot"
  entry := entry
  readable := readable
  writable := writable
  state _ _ _ := False
  resourceFootprint _ _ _ := False
  result := result
  sufficient _ _ := True
  secret _ _ _ := False
  callees := []
  effects _ _ _ effs := effs = []
  stackBound isa _ _ := stackBytes isa

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a s m' _ _ hres
  dsimp only [spec] at hres
  by_cases hmul : slotVal m a * slotDurationMs m a < 2 ^ 64
  · by_cases hadd : genesisTimeMsVal (genesisTimeVal m a) + slotVal m a * slotDurationMs m a < 2 ^ 64
    · rw [result_ok hmul hadd] at hres
      rw [hres.1]; decide
    · rw [result_overflow (Or.inr (by omega))] at hres
      rw [hres]; decide
  · rw [result_overflow (Or.inl (by omega))] at hres
    rw [hres]; decide

end Lantern.Reference.ComputeTimeAtSlot
