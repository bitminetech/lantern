import EthLib.Consensus.DataAvailability.Column
import EthLib.Consensus.Preset
import LanternReference.Common

/-!
EthLib-backed reference and ISA-independent `Lantern.Contract.Spec` for
`lantern_compute_max_data_column_sidecar_size` (`docs/reference/networking.md`,
`Role: L1`, `ARCHITECTURE.md` sections 3, 6, 8).

Across `gloas` fork and both presets (`mainnet`, `minimal`), computes the maximum
SSZ size of a `DataColumnSidecar` via `EthLib.Consensus.computeMaxDataColumnSidecarSize`:
`56 + largestBlobLimit * 2096` where `largestBlobLimit` is the maximum of
`MAX_BLOBS_PER_BLOCK_ELECTRA` and `MAX_BLOBS_PER_BLOCK` across all `BLOB_SCHEDULE`
entries. Returns `Status.OK` (`0`) and writes the `u64` result to `out` when it
fits in `u64` (`< 2^64`), or returns `Status.INVALID_OVERFLOW` (`4`) and leaves
memory unchanged otherwise.
-/
namespace Lantern.Reference.ComputeMaxDataColumnSidecarSize

open Lantern.Reference
open Lantern.Contract
open Lantern.Models

/-- ABI and preset arguments for `lantern_compute_max_data_column_sidecar_size(config, out)`. -/
structure Args where
  preset : Preset
  config : Nat
  out : Nat
  deriving DecidableEq, Repr

/-- ABI pointer arguments in signature order. -/
def argsList (a : Args) : List Nat := [a.config, a.out]

/-- Total byte size of `Config` (`CONFIG_SIZE` in `include/lantern.inc`). -/
def configSize : Nat := 1928

/-- Byte offsets and bounds within `Config` (`include/lantern.inc`). -/
def maxBlobsPerBlockElectraOffset : Nat := 208
def blobScheduleCountOffset : Nat := 400
def blobScheduleOffset : Nat := 408
def blobScheduleMax : Nat := 32

/-- Fixed bytes and per-blob Cell+KZGProof bytes of a gloas `DataColumnSidecar`. -/
def sidecarFixedBytes : Nat := 56
def sidecarBlobBytes : Nat := 2096

/-- Map `Lantern.Models.Preset` to `EthLib.Consensus.Preset`. -/
def toEthLibPreset : Preset → EthLib.Consensus.Preset
  | .mainnet => EthLib.Consensus.Preset.mainnet
  | .minimal => EthLib.Consensus.Preset.minimal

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

/-- Number of `BLOB_SCHEDULE` entries in `Config` at `cfg`. -/
def blobScheduleCount (m : Memory) (cfg : Nat) : Nat :=
  u64At m (cfg + blobScheduleCountOffset)

/-- `i`-th `BLOB_SCHEDULE` entry's `EPOCH`. -/
def blobEntryEpoch (m : Memory) (cfg i : Nat) : Nat :=
  u64At m (cfg + blobScheduleOffset + 16 * i)

/-- `i`-th `BLOB_SCHEDULE` entry's `MAX_BLOBS_PER_BLOCK`. -/
def blobEntryLimit (m : Memory) (cfg i : Nat) : Nat :=
  u64At m (cfg + blobScheduleOffset + 16 * i + 8)

/-- Read `BLOB_SCHEDULE` entries from memory at `cfg` as `EthLib.Consensus.BlobScheduleEntry` list. -/
def blobScheduleList (m : Memory) (cfg : Nat) : List EthLib.Consensus.BlobScheduleEntry :=
  (List.range (blobScheduleCount m cfg)).map fun i =>
    ⟨UInt64.ofNat (blobEntryEpoch m cfg i), UInt64.ofNat (blobEntryLimit m cfg i)⟩

/-- Construct an `EthLib.Consensus.Config` carrying `MAX_BLOBS_PER_BLOCK_ELECTRA` and
`BLOB_SCHEDULE` from memory at `cfg`. -/
@[irreducible] def configAt (m : Memory) (cfg : Nat) : EthLib.Consensus.Config :=
  { EthLib.Consensus.Config.mainnet with
    MAX_BLOBS_PER_BLOCK_ELECTRA := UInt64.ofNat (u64At m (cfg + maxBlobsPerBlockElectraOffset))
    BLOB_SCHEDULE := blobScheduleList m cfg }

private theorem configAt_electraLimit (m : Memory) (cfg : Nat) :
    (configAt m cfg).MAX_BLOBS_PER_BLOCK_ELECTRA =
      UInt64.ofNat (u64At m (cfg + maxBlobsPerBlockElectraOffset)) := by
  unfold configAt; rfl

private theorem configAt_schedule (m : Memory) (cfg : Nat) :
    (configAt m cfg).BLOB_SCHEDULE = blobScheduleList m cfg := by
  unfold configAt; rfl

/-- Forward scan of `BLOB_SCHEDULE` entries `[idx, idx + rem)`, matching the assembly loop. -/
def scanMaxBlobs (m : Memory) (cfg : Nat) : Nat → Nat → Nat → Nat
  | _, 0, curMax => curMax
  | idx, rem + 1, curMax =>
    let lim := blobEntryLimit m cfg idx
    scanMaxBlobs m cfg (idx + 1) rem (if curMax < lim then lim else curMax)

private theorem scanMaxBlobs_lt (m : Memory) (cfg : Nat) :
    ∀ idx rem curMax, curMax < 2 ^ 64 → scanMaxBlobs m cfg idx rem curMax < 2 ^ 64
  | _, 0, _, h => h
  | idx, rem + 1, curMax, h => by
    unfold scanMaxBlobs
    apply scanMaxBlobs_lt
    split
    · exact u64At_lt m _
    · exact h

private theorem max_uint64_ofNat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    max (UInt64.ofNat a) (UInt64.ofNat b) =
      UInt64.ofNat (if a < b then b else a) := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  have hlt1 : (UInt64.ofNat a).toNat = a := UInt64.toNat_ofNat_of_lt' ha
  have hlt2 : (UInt64.ofNat b).toNat = b := UInt64.toNat_ofNat_of_lt' hb
  change (if UInt64.ofNat a ≤ UInt64.ofNat b then UInt64.ofNat b else UInt64.ofNat a).toNat =
    (UInt64.ofNat (if a < b then b else a)).toNat
  have hle_iff : (UInt64.ofNat a ≤ UInt64.ofNat b) ↔ a ≤ b := by
    change (UInt64.ofNat a).toNat ≤ (UInt64.ofNat b).toNat ↔ a ≤ b
    rw [hlt1, hlt2]
  by_cases h1 : UInt64.ofNat a ≤ UInt64.ofNat b <;> by_cases h2 : a < b
  · simp [h1, h2]
  · have hle : a ≤ b := hle_iff.mp h1
    have heq : a = b := by omega
    subst heq; simp [h2]
  · exact absurd (hle_iff.mpr (by omega)) h1
  · simp [h1, h2]

private theorem foldl_range'_eq_scanMaxBlobs (m : Memory) (cfg : Nat) :
    ∀ rem idx curMax, curMax < 2 ^ 64 →
      (List.range' idx rem).foldl
        (fun acc i => max acc (UInt64.ofNat (blobEntryLimit m cfg i)))
        (UInt64.ofNat curMax) =
      UInt64.ofNat (scanMaxBlobs m cfg idx rem curMax)
  | 0, _, curMax, _ => by simp [List.range', scanMaxBlobs]
  | rem + 1, idx, curMax, hcur => by
    simp only [List.range', List.foldl_cons, scanMaxBlobs]
    have hmax := max_uint64_ofNat hcur (u64At_lt m (cfg + blobScheduleOffset + 16 * idx + 8))
    change max (UInt64.ofNat curMax) (UInt64.ofNat (blobEntryLimit m cfg idx)) =
      UInt64.ofNat (if curMax < blobEntryLimit m cfg idx then blobEntryLimit m cfg idx else curMax) at hmax
    rw [hmax]
    apply foldl_range'_eq_scanMaxBlobs
    split
    · exact u64At_lt m _
    · exact hcur

/-- Maximum blob limit computed by scanning `MAX_BLOBS_PER_BLOCK_ELECTRA` and `BLOB_SCHEDULE`. -/
def maxBlobs (m : Memory) (cfg : Nat) : Nat :=
  scanMaxBlobs m cfg 0 (blobScheduleCount m cfg) (u64At m (cfg + maxBlobsPerBlockElectraOffset))

theorem maxBlobs_lt (m : Memory) (cfg : Nat) : maxBlobs m cfg < 2 ^ 64 :=
  scanMaxBlobs_lt m cfg 0 (blobScheduleCount m cfg) _ (u64At_lt m _)

theorem largestBlobLimit_configAt (m : Memory) (cfg : Nat) :
    (configAt m cfg).largestBlobLimit = UInt64.ofNat (maxBlobs m cfg) := by
  unfold EthLib.Consensus.Config.largestBlobLimit
  rw [configAt_electraLimit, configAt_schedule, blobScheduleList, List.foldl_map]
  simp only
  rw [List.range_eq_range']
  exact foldl_range'_eq_scanMaxBlobs m cfg (blobScheduleCount m cfg) 0
    (u64At m (cfg + maxBlobsPerBlockElectraOffset)) (u64At_lt m _)

theorem largestBlobLimit_toNat_eq (m : Memory) (cfg : Nat) :
    (configAt m cfg).largestBlobLimit.toNat = maxBlobs m cfg := by
  rw [largestBlobLimit_configAt]
  exact UInt64.toNat_ofNat_of_lt' (maxBlobs_lt m cfg)

private theorem sidecar_minSize_eq (p : Preset) :
    (EthLib.Serialization.Ssz.SszType.desc
      (EthLib.Consensus.DataColumnSidecar (toEthLibPreset p) .glamsterdam)).minSize =
        sidecarFixedBytes := by
  cases p <;> decide

private theorem blob_bytes_eq :
    EthLib.Cryptography.Kzg.Constants.BYTES_PER_CELL +
      EthLib.Cryptography.Kzg.Constants.BYTES_PER_PROOF = sidecarBlobBytes := by
  decide

/-- Exact untruncated `DataColumnSidecar` max size from EthLib components. -/
def rawSidecarSize (p : Preset) (m : Memory) (cfg : Nat) : Nat :=
  (EthLib.Serialization.Ssz.SszType.desc
    (EthLib.Consensus.DataColumnSidecar (toEthLibPreset p) .glamsterdam)).minSize +
    (configAt m cfg).largestBlobLimit.toNat *
      (EthLib.Cryptography.Kzg.Constants.BYTES_PER_CELL +
        EthLib.Cryptography.Kzg.Constants.BYTES_PER_PROOF)

theorem rawSidecarSize_eq (p : Preset) (m : Memory) (cfg : Nat) :
    rawSidecarSize p m cfg = sidecarFixedBytes + maxBlobs m cfg * sidecarBlobBytes := by
  unfold rawSidecarSize
  rw [sidecar_minSize_eq p, largestBlobLimit_toNat_eq m cfg, blob_bytes_eq]

/-- EthLib-backed reference for `lantern_compute_max_data_column_sidecar_size`:
`some size` when `size < 2^64` (matching `EthLib.Consensus.computeMaxDataColumnSidecarSize`),
`none` on `u64` overflow. -/
def ref (p : Preset) (m : Memory) (cfg : Nat) : Option Nat :=
  if rawSidecarSize p m cfg < 2 ^ 64 then
    some (EthLib.Consensus.computeMaxDataColumnSidecarSize (toEthLibPreset p) (configAt m cfg)).toNat
  else
    none

theorem ref_eq_if (p : Preset) (m : Memory) (cfg : Nat) :
    ref p m cfg =
      if sidecarFixedBytes + maxBlobs m cfg * sidecarBlobBytes < 2 ^ 64 then
        some (sidecarFixedBytes + maxBlobs m cfg * sidecarBlobBytes)
      else
        none := by
  unfold ref EthLib.Consensus.computeMaxDataColumnSidecarSize
  change (if rawSidecarSize p m cfg < 2 ^ 64 then
      some (UInt64.ofNat (min (rawSidecarSize p m cfg) EthLib.Consensus.UINT64_MAX.toNat)).toNat
    else none) = _
  rw [rawSidecarSize_eq p m cfg]
  have hmax : EthLib.Consensus.UINT64_MAX.toNat = 2 ^ 64 - 1 := by decide
  rw [hmax]
  by_cases hc : sidecarFixedBytes + maxBlobs m cfg * sidecarBlobBytes < 2 ^ 64
  · simp only [hc, ↓reduceIte]
    have hmin : min (sidecarFixedBytes + maxBlobs m cfg * sidecarBlobBytes) (2 ^ 64 - 1) =
        sidecarFixedBytes + maxBlobs m cfg * sidecarBlobBytes := Nat.min_eq_left (by omega)
    rw [hmin, UInt64.toNat_ofNat_of_lt' hc]
  · simp only [hc, ↓reduceIte]

/-- Caller must:
- `config` is 8-byte aligned and non-wrapping over `CONFIG_SIZE` (`1928`) bytes, with `BLOB_SCHEDULE_COUNT ≤ 32`.
- `out` is 8-byte aligned, non-wrapping over `8` bytes, and byte-disjoint from `config`. -/
def entry (m : Memory) (a : Args) : Prop :=
  a.config % 8 = 0 ∧ a.out % 8 = 0 ∧
  Fits a.config configSize ∧ Fits a.out 8 ∧
  Apart a.config configSize a.out 8 ∧
  blobScheduleCount m a.config ≤ blobScheduleMax

def readable (_ : Memory) (a : Args) (p : Address) : Prop :=
  Within a.config configSize p

def writable (_ : Memory) (a : Args) (p : Address) : Prop :=
  Within a.out 8 p

def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  match ref a.preset m a.config with
  | some val => status = Status.OK ∧ HoldsU64 m' a.out val
  | none => status = Status.INVALID_OVERFLOW ∧ ∀ p, m' p = m p

theorem result_no_overflow {m : Memory} {a : Args} {status : Nat} {m' : Memory}
    (hlt : sidecarFixedBytes + maxBlobs m a.config * sidecarBlobBytes < 2 ^ 64) :
    result m a status m' ↔
      status = Status.OK ∧ HoldsU64 m' a.out (sidecarFixedBytes + maxBlobs m a.config * sidecarBlobBytes) := by
  unfold result
  rw [ref_eq_if]; simp only [hlt, ↓reduceIte]

theorem result_overflow {m : Memory} {a : Args} {status : Nat} {m' : Memory}
    (hge : 2 ^ 64 ≤ sidecarFixedBytes + maxBlobs m a.config * sidecarBlobBytes) :
    result m a status m' ↔
      status = Status.INVALID_OVERFLOW ∧ ∀ p, m' p = m p := by
  unfold result
  rw [ref_eq_if]
  simp only [show ¬(sidecarFixedBytes + maxBlobs m a.config * sidecarBlobBytes < 2 ^ 64) by omega, ↓reduceIte]

/-- Documented stack bound per ISA (`docs/reference/networking.md`). -/
def stackBytes : Isa → Nat
  | .x86_64 => 8
  | .arm64 => 0
  | .riscv64 => 0

/-- ISA-independent contract for `lantern_compute_max_data_column_sidecar_size`. -/
def spec : Spec Args where
  name := "lantern_compute_max_data_column_sidecar_size"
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
  by_cases hlt : sidecarFixedBytes + maxBlobs m a.config * sidecarBlobBytes < 2 ^ 64
  · rw [result_no_overflow hlt] at hres
    rw [hres.1]; decide
  · rw [result_overflow (by omega)] at hres
    rw [hres.1]; decide

end Lantern.Reference.ComputeMaxDataColumnSidecarSize
