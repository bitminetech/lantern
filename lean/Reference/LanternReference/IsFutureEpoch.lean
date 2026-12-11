import EthLib.Consensus.Gossip.Seen
import LanternReference.Common

/-!
EthLib-backed reference and ISA-independent `Lantern.Contract.Spec` for
`lantern_is_future_epoch` (`docs/reference/networking.md`, `Role: L1`, all 8 forks
`phase0..gloas` across `mainnet` and `minimal` presets).

Computes `EthLib.Consensus.Store.isFutureEpoch` for `(store, epoch, current_time_ms)`:
let `latest = current_time_ms + store.config.MAXIMUM_GOSSIP_CLOCK_DISPARITY`.
If `latest < store.genesis_time_ms`, returns `1`; otherwise computes
`slot = (latest - store.genesis_time_ms) / store.config.SLOT_DURATION_MS` and
`current_epoch = slot >>> LOG2_SLOTS_PER_EPOCH`, and returns `1` if `current_epoch < epoch` else `0`.

Note on `CapacityRulesOutTooSmall`: `lantern_is_future_epoch` is an L1 `LOCAL_FUNCTION`
returning a boolean `flag ∈ {0, 1}` rather than a `Status` code, so `1` represents `true`
rather than `Status.BUFFER_TOO_SMALL`.
-/
namespace Lantern.Reference.IsFutureEpoch

open Lantern.Reference
open Lantern.Contract
open Lantern.Models

/-- Field byte offsets in `Store` and `Config` (`include/lantern.inc`). -/
def STORE_GENESIS_TIME_MS_OFFSET : Nat := 16
def STORE_CONFIG_OFFSET : Nat := 296
def CONFIG_SLOT_DURATION_MS_OFFSET : Nat := 120
def CONFIG_MAXIMUM_GOSSIP_CLOCK_DISPARITY_OFFSET : Nat := 344
def STORE_SLOT_DURATION_MS_OFFSET : Nat := STORE_CONFIG_OFFSET + CONFIG_SLOT_DURATION_MS_OFFSET
def STORE_MAX_DISPARITY_OFFSET : Nat :=
  STORE_CONFIG_OFFSET + CONFIG_MAXIMUM_GOSSIP_CLOCK_DISPARITY_OFFSET
def CONFIG_SIZE : Nat := 1928
def STORE_FIXED : Nat := STORE_CONFIG_OFFSET + CONFIG_SIZE

/-- ABI and preset arguments for `lantern_is_future_epoch(store, epoch, current_time_ms)`. -/
structure Args where
  preset : Preset
  store : Nat
  epoch : Nat
  currentTimeMs : Nat
  deriving DecidableEq, Repr

/-- Register arguments in core ABI order (`store`, `epoch`, `current_time_ms`). -/
def argsList (a : Args) : List Nat := [a.store, a.epoch, a.currentTimeMs]

/-- Map `Lantern.Models.Preset` to `EthLib.Consensus.Preset`. -/
def toEthLibPreset : Preset → EthLib.Consensus.Preset
  | .mainnet => EthLib.Consensus.Preset.mainnet
  | .minimal => EthLib.Consensus.Preset.minimal

/-- `LOG2_SLOTS_PER_EPOCH` for each build preset (`include/{mainnet,minimal}/preset.inc`). -/
def log2SlotsPerEpoch : Preset → Nat
  | .mainnet => 5
  | .minimal => 3

def slotsPerEpoch (p : Preset) : Nat :=
  (toEthLibPreset p).SLOTS_PER_EPOCH.toNat

theorem slotsPerEpoch_eq_pow (p : Preset) :
    slotsPerEpoch p = 2 ^ log2SlotsPerEpoch p := by
  cases p <;> rfl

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

/-- `store.genesis_time_ms` read at offset `16`. -/
def genesisTimeMs (m : Memory) (a : Args) : Nat :=
  u64At m (a.store + STORE_GENESIS_TIME_MS_OFFSET)

/-- `store.config.SLOT_DURATION_MS` read at offset `416` (`0x1a0`). -/
def slotDurationMs (m : Memory) (a : Args) : Nat :=
  u64At m (a.store + STORE_SLOT_DURATION_MS_OFFSET)

/-- `store.config.MAXIMUM_GOSSIP_CLOCK_DISPARITY` read at offset `640` (`0x280`). -/
def maxGossipClockDisparity (m : Memory) (a : Args) : Nat :=
  u64At m (a.store + STORE_MAX_DISPARITY_OFFSET)

theorem genesisTimeMs_lt (m : Memory) (a : Args) : genesisTimeMs m a < 2 ^ 64 := u64At_lt m _
theorem slotDurationMs_lt (m : Memory) (a : Args) : slotDurationMs m a < 2 ^ 64 := u64At_lt m _
theorem maxGossipClockDisparity_lt (m : Memory) (a : Args) :
    maxGossipClockDisparity m a < 2 ^ 64 := u64At_lt m _

/-- Construct an `EthLib.Consensus.Config` carrying `SLOT_DURATION_MS` and
`MAXIMUM_GOSSIP_CLOCK_DISPARITY` from `store.config`. -/
def configAt (m : Memory) (a : Args) : EthLib.Consensus.Config :=
  { EthLib.Consensus.Config.mainnet with
    SLOT_DURATION_MS := UInt64.ofNat (slotDurationMs m a)
    MAXIMUM_GOSSIP_CLOCK_DISPARITY := UInt64.ofNat (maxGossipClockDisparity m a) }

private def zeroRoot : EthLib.Consensus.Root := Vector.replicate 32 0
private def zeroCheckpoint : EthLib.Consensus.Checkpoint := ⟨0, zeroRoot⟩

/-- Construct an `EthLib.Consensus.Store` carrying `genesisTimeMs` from memory. -/
def storeAt (m : Memory) (a : Args) :
    EthLib.Consensus.Store (toEthLibPreset a.preset) .phase0 where
  timeMs := 0
  genesisTimeMs := UInt64.ofNat (genesisTimeMs m a)
  justifiedCheckpoint := zeroCheckpoint
  finalizedCheckpoint := zeroCheckpoint
  unrealizedJustifiedCheckpoint := zeroCheckpoint
  unrealizedFinalizedCheckpoint := zeroCheckpoint
  proposerBoostRoot := zeroRoot
  equivocatingIndices := []
  blocks := ∅
  blockStates := ∅
  blockTimeliness := ∅
  ptcTimeliness := fun h => absurd h (by decide)
  checkpointStates := ∅
  latestMessages := ∅
  unrealizedJustifications := ∅
  payloads := fun h => absurd h (by decide)
  payloadTimelinessVote := fun h => absurd h (by decide)
  payloadDataAvailabilityVote := fun h => absurd h (by decide)
  inclusionLists := fun h => absurd h (by decide)
  payloadInclusionListSatisfaction := fun h => absurd h (by decide)

private theorem storeAt_genesisTimeMs (m : Memory) (a : Args) :
    (storeAt m a).genesisTimeMs = UInt64.ofNat (genesisTimeMs m a) := rfl

private theorem configAt_slotDurationMs (m : Memory) (a : Args) :
    (configAt m a).SLOT_DURATION_MS = UInt64.ofNat (slotDurationMs m a) := rfl

private theorem configAt_maxGossipClockDisparity (m : Memory) (a : Args) :
    (configAt m a).MAXIMUM_GOSSIP_CLOCK_DISPARITY = UInt64.ofNat (maxGossipClockDisparity m a) := rfl

/-- EthLib reference result for `lantern_is_future_epoch`. -/
def ref (m : Memory) (a : Args) : Except EthLib.Consensus.ForkChoiceError Bool :=
  (storeAt m a).isFutureEpoch (configAt m a) (UInt64.ofNat a.epoch) (UInt64.ofNat a.currentTimeMs)

private theorem uint64_ofNat_toNat_eq (n : Nat) (h : n < 2 ^ 64) :
    (UInt64.ofNat n).toNat = n :=
  UInt64.toNat_ofNat_of_lt' h

theorem ref_eq_before_genesis {m : Memory} {a : Args}
    (ht : a.currentTimeMs < 2 ^ 64)
    (hnoOv : a.currentTimeMs + maxGossipClockDisparity m a < 2 ^ 64)
    (hbefore : a.currentTimeMs + maxGossipClockDisparity m a < genesisTimeMs m a) :
    ref m a = .ok true := by
  have hdisp_lt := maxGossipClockDisparity_lt m a
  have hgen_lt := genesisTimeMs_lt m a
  have ht_eq : (UInt64.ofNat a.currentTimeMs).toNat = a.currentTimeMs :=
    uint64_ofNat_toNat_eq _ ht
  have hd_eq : (UInt64.ofNat (maxGossipClockDisparity m a)).toNat = maxGossipClockDisparity m a :=
    uint64_ofNat_toNat_eq _ hdisp_lt
  have hsum_lt : (UInt64.ofNat a.currentTimeMs).toNat +
      (UInt64.ofNat (maxGossipClockDisparity m a)).toNat < 2 ^ 64 := by
    rw [ht_eq, hd_eq]; exact hnoOv
  have hsum_toNat :
      (UInt64.ofNat a.currentTimeMs + UInt64.ofNat (maxGossipClockDisparity m a)).toNat =
        a.currentTimeMs + maxGossipClockDisparity m a := by
    rw [UInt64.toNat_add, ht_eq, hd_eq, Nat.mod_eq_of_lt hnoOv]
  have hlt_u64 :
      UInt64.ofNat a.currentTimeMs + UInt64.ofNat (maxGossipClockDisparity m a) <
        UInt64.ofNat (genesisTimeMs m a) := by
    rw [UInt64.lt_iff_toNat_lt, hsum_toNat, uint64_ofNat_toNat_eq _ hgen_lt]
    exact hbefore
  unfold ref EthLib.Consensus.Store.isFutureEpoch EthLib.Base.Uint64.addChecked
  simp only [storeAt_genesisTimeMs, configAt_maxGossipClockDisparity,
    hsum_lt, hlt_u64, ↓reduceIte, Except.mapError, bind, Except.bind, pure, Except.pure]

theorem ref_eq_after_genesis {m : Memory} {a : Args}
    (hep : a.epoch < 2 ^ 64) (ht : a.currentTimeMs < 2 ^ 64)
    (hnoOv : a.currentTimeMs + maxGossipClockDisparity m a < 2 ^ 64)
    (hafter : genesisTimeMs m a ≤ a.currentTimeMs + maxGossipClockDisparity m a)
    (hnz : 0 < slotDurationMs m a) :
    ref m a =
      .ok (decide (((a.currentTimeMs + maxGossipClockDisparity m a - genesisTimeMs m a) /
        slotDurationMs m a) >>> log2SlotsPerEpoch a.preset < a.epoch)) := by
  have hdisp_lt := maxGossipClockDisparity_lt m a
  have hgen_lt := genesisTimeMs_lt m a
  have hdur_lt := slotDurationMs_lt m a
  have ht_eq := uint64_ofNat_toNat_eq _ ht
  have hd_eq := uint64_ofNat_toNat_eq _ hdisp_lt
  have hgen_eq := uint64_ofNat_toNat_eq _ hgen_lt
  have hdur_eq := uint64_ofNat_toNat_eq _ hdur_lt
  have hep_eq := uint64_ofNat_toNat_eq _ hep
  have hsum_lt : (UInt64.ofNat a.currentTimeMs).toNat +
      (UInt64.ofNat (maxGossipClockDisparity m a)).toNat < 2 ^ 64 := by
    rw [ht_eq, hd_eq]; exact hnoOv
  have hsum_toNat :
      (UInt64.ofNat a.currentTimeMs + UInt64.ofNat (maxGossipClockDisparity m a)).toNat =
        a.currentTimeMs + maxGossipClockDisparity m a := by
    rw [UInt64.toNat_add, ht_eq, hd_eq, Nat.mod_eq_of_lt hnoOv]
  have hnot_lt :
      ¬(UInt64.ofNat a.currentTimeMs + UInt64.ofNat (maxGossipClockDisparity m a) <
        UInt64.ofNat (genesisTimeMs m a)) := by
    rw [UInt64.lt_iff_toNat_lt, hsum_toNat, hgen_eq]; omega
  have hle_u64 :
      UInt64.ofNat (genesisTimeMs m a) ≤
        UInt64.ofNat a.currentTimeMs + UInt64.ofNat (maxGossipClockDisparity m a) := by
    rw [UInt64.le_iff_toNat_le, hgen_eq, hsum_toNat]; exact hafter
  have hne_u64 : UInt64.ofNat (slotDurationMs m a) ≠ 0 := by
    intro h0
    have := congrArg UInt64.toNat h0
    rw [hdur_eq, UInt64.toNat_zero] at this
    omega
  have hsub_toNat :
      ((UInt64.ofNat a.currentTimeMs + UInt64.ofNat (maxGossipClockDisparity m a)) -
        UInt64.ofNat (genesisTimeMs m a)).toNat =
          a.currentTimeMs + maxGossipClockDisparity m a - genesisTimeMs m a := by
    rw [UInt64.toNat_sub_of_le _ _ hle_u64, hsum_toNat, hgen_eq]
  have hdiv_toNat :
      (((UInt64.ofNat a.currentTimeMs + UInt64.ofNat (maxGossipClockDisparity m a)) -
        UInt64.ofNat (genesisTimeMs m a)) / UInt64.ofNat (slotDurationMs m a)).toNat =
          (a.currentTimeMs + maxGossipClockDisparity m a - genesisTimeMs m a) /
            slotDurationMs m a := by
    rw [UInt64.toNat_div, hsub_toNat, hdur_eq]
  unfold ref EthLib.Consensus.Store.isFutureEpoch EthLib.Consensus.computeSlotAtTimeMs
    EthLib.Consensus.computeEpochAtSlot EthLib.Base.Uint64.addChecked
    EthLib.Base.Uint64.subChecked EthLib.Base.Uint64.divChecked
  simp only [storeAt_genesisTimeMs, configAt_slotDurationMs, configAt_maxGossipClockDisparity,
    hsum_lt, hnot_lt, hle_u64, hne_u64, ↓reduceIte, Except.mapError, bind, Except.bind,
    pure, Except.pure]
  have hspe : (toEthLibPreset a.preset).SLOTS_PER_EPOCH.toNat = 2 ^ log2SlotsPerEpoch a.preset := by
    cases a.preset <;> rfl
  have hlt_iff :
      ((UInt64.ofNat a.currentTimeMs + UInt64.ofNat (maxGossipClockDisparity m a) -
          UInt64.ofNat (genesisTimeMs m a)) / UInt64.ofNat (slotDurationMs m a) /
          (toEthLibPreset a.preset).SLOTS_PER_EPOCH < UInt64.ofNat a.epoch) ↔
        ((a.currentTimeMs + maxGossipClockDisparity m a - genesisTimeMs m a) /
          slotDurationMs m a) >>> log2SlotsPerEpoch a.preset < a.epoch := by
    rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_div, hdiv_toNat, hspe, hep_eq,
      ← Nat.shiftRight_eq_div_pow]
  exact congrArg Except.ok (Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using hlt_iff))

/-- Caller must:
- `store` points to an 8-byte aligned, non-wrapping `STORE_FIXED`-byte (`2224`-byte) `Store` buffer.
- `epoch` and `currentTimeMs` fit in 64-bit unsigned integers (`< 2^64`).
- `store.config.SLOT_DURATION_MS` is nonzero (`0 < slotDurationMs m a`).
- `currentTimeMs + store.config.MAXIMUM_GOSSIP_CLOCK_DISPARITY < 2^64`. -/
def entry (m : Memory) (a : Args) : Prop :=
  a.store % 8 = 0 ∧ Fits a.store STORE_FIXED ∧
  a.epoch < 2 ^ 64 ∧
  a.currentTimeMs < 2 ^ 64 ∧
  0 < slotDurationMs m a ∧
  a.currentTimeMs + maxGossipClockDisparity m a < 2 ^ 64

def readable (_ : Memory) (a : Args) (p : Address) : Prop :=
  Within a.store STORE_FIXED p

def writable (_ : Memory) (_ : Args) (_ : Address) : Prop := False

def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  (∀ p, m' p = m p) ∧
  match ref m a with
  | .ok b => status = if b then 1 else 0
  | .error _ => False

theorem result_before_genesis {m : Memory} {a : Args} {status : Nat} {m' : Memory}
    (ht : a.currentTimeMs < 2 ^ 64)
    (hnoOv : a.currentTimeMs + maxGossipClockDisparity m a < 2 ^ 64)
    (hbefore : a.currentTimeMs + maxGossipClockDisparity m a < genesisTimeMs m a) :
    result m a status m' ↔ (∀ p, m' p = m p) ∧ status = 1 := by
  unfold result
  rw [ref_eq_before_genesis ht hnoOv hbefore]
  rfl

theorem result_after_genesis {m : Memory} {a : Args} {status : Nat} {m' : Memory}
    (hep : a.epoch < 2 ^ 64) (ht : a.currentTimeMs < 2 ^ 64)
    (hnoOv : a.currentTimeMs + maxGossipClockDisparity m a < 2 ^ 64)
    (hafter : genesisTimeMs m a ≤ a.currentTimeMs + maxGossipClockDisparity m a)
    (hnz : 0 < slotDurationMs m a) :
    result m a status m' ↔
      (∀ p, m' p = m p) ∧
      status =
        if ((a.currentTimeMs + maxGossipClockDisparity m a - genesisTimeMs m a) /
            slotDurationMs m a) >>> log2SlotsPerEpoch a.preset < a.epoch
        then 1 else 0 := by
  unfold result
  rw [ref_eq_after_genesis hep ht hnoOv hafter hnz]
  simp only [decide_eq_true_eq]

/-- Documented stack bound per ISA (`docs/reference/networking.md`). -/
def stackBytes : Isa → Nat
  | .x86_64 => 8
  | .arm64 => 0
  | .riscv64 => 0

/-- ISA-independent contract for `lantern_is_future_epoch`. -/
def spec : Spec Args where
  name := "lantern_is_future_epoch"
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

end Lantern.Reference.IsFutureEpoch
