import EthLib.Consensus.Gossip.Seen
import LanternReference.Common

/-!
EthLib-backed reference and ISA-independent `Lantern.Contract.Spec` for
`lantern_is_future_slot` (`docs/reference/networking.md`, `Role: L1`).

Returns `1` when `current_time_ms + MAXIMUM_GOSSIP_CLOCK_DISPARITY` is before the
start of `slot` (including any `slot` whose start time does not fit in a `u64`),
else `0`, using `EthLib.Consensus.Store.isFutureSlot`.
-/
namespace Lantern.Reference.IsFutureSlot

open Lantern.Reference
open Lantern.Contract
open Lantern.Models

/-- `Store` and `Config` byte offsets and fixed size (`include/lantern.inc`). -/
def STORE_GENESIS_TIME_MS : Nat := 16
def STORE_CONFIG : Nat := 296
def CONFIG_SLOT_DURATION_MS : Nat := 120
def CONFIG_MAXIMUM_GOSSIP_CLOCK_DISPARITY : Nat := 344
def STORE_SLOT_DURATION_MS : Nat := STORE_CONFIG + CONFIG_SLOT_DURATION_MS
def STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY : Nat :=
  STORE_CONFIG + CONFIG_MAXIMUM_GOSSIP_CLOCK_DISPARITY
def CONFIG_SIZE : Nat := 1928
def STORE_FIXED : Nat := STORE_CONFIG + CONFIG_SIZE

/-- ABI arguments for `lantern_is_future_slot(store, slot, current_time_ms)`. -/
structure Args where
  store : Nat
  slot : Nat
  current_time_ms : Nat
  deriving DecidableEq, Repr

/-- Core ABI argument values in register order (`store`, `slot`, `current_time_ms`). -/
def argsList (a : Args) : List Nat := [a.store, a.slot, a.current_time_ms]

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

/-- `store.genesis_time_ms` read from `store` at byte offset `16`. -/
def genesisTimeMs (m : Memory) (a : Args) : Nat :=
  u64At m (a.store + STORE_GENESIS_TIME_MS)

/-- `store.config.SLOT_DURATION_MS` read from `store` at byte offset `416`. -/
def slotDurationMs (m : Memory) (a : Args) : Nat :=
  u64At m (a.store + STORE_SLOT_DURATION_MS)

/-- `store.config.MAXIMUM_GOSSIP_CLOCK_DISPARITY` read from `store` at byte offset `640`. -/
def maxGossipClockDisparity (m : Memory) (a : Args) : Nat :=
  u64At m (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY)

/-- Construct an `EthLib.Consensus.Config` carrying `SLOT_DURATION_MS` and
`MAXIMUM_GOSSIP_CLOCK_DISPARITY`. -/
def configAt (m : Memory) (a : Args) : EthLib.Consensus.Config :=
  { EthLib.Consensus.Config.mainnet with
    SLOT_DURATION_MS := UInt64.ofNat (slotDurationMs m a)
    MAXIMUM_GOSSIP_CLOCK_DISPARITY := UInt64.ofNat (maxGossipClockDisparity m a) }

/-- Construct an `EthLib.Consensus.Store` carrying `genesisTimeMs`. -/
def storeAt (m : Memory) (a : Args) : EthLib.Consensus.Store .mainnet .phase0 where
  timeMs := 0
  genesisTimeMs := UInt64.ofNat (genesisTimeMs m a)
  justifiedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  finalizedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  unrealizedJustifiedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  unrealizedFinalizedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  proposerBoostRoot := Vector.replicate 32 0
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

/-- Saturated slot start time in milliseconds, clamped to `2 ^ 64 - 1`. -/
def slotTimeSat (m : Memory) (a : Args) : Nat :=
  min (a.slot * slotDurationMs m a + genesisTimeMs m a) (2 ^ 64 - 1)

/-- Current time plus gossip clock disparity in milliseconds. -/
def latestTime (m : Memory) (a : Args) : Nat :=
  a.current_time_ms + maxGossipClockDisparity m a

/-- EthLib reference result for `lantern_is_future_slot`. -/
def ref (m : Memory) (a : Args) : Except EthLib.Consensus.ForkChoiceError Bool :=
  (storeAt m a).isFutureSlot (configAt m a) (UInt64.ofNat a.slot) (UInt64.ofNat a.current_time_ms)

theorem ref_eq {m : Memory} {a : Args}
    (hs : a.slot < 2 ^ 64) (ht : a.current_time_ms < 2 ^ 64)
    (hd_nz : slotDurationMs m a ≠ 0)
    (hlatest_lt : latestTime m a < 2 ^ 64 - 1) :
    ref m a = .ok (decide (latestTime m a < slotTimeSat m a)) := by
  have hg_lt : genesisTimeMs m a < 2 ^ 64 := u64At_lt m _
  have hd_lt : slotDurationMs m a < 2 ^ 64 := u64At_lt m _
  have hdisp_lt : maxGossipClockDisparity m a < 2 ^ 64 := u64At_lt m _
  have hs_n : (UInt64.ofNat a.slot).toNat = a.slot := UInt64.toNat_ofNat_of_lt' hs
  have ht_n : (UInt64.ofNat a.current_time_ms).toNat = a.current_time_ms :=
    UInt64.toNat_ofNat_of_lt' ht
  have hg_n : (UInt64.ofNat (genesisTimeMs m a)).toNat = genesisTimeMs m a :=
    UInt64.toNat_ofNat_of_lt' hg_lt
  have hd_n : (UInt64.ofNat (slotDurationMs m a)).toNat = slotDurationMs m a :=
    UInt64.toNat_ofNat_of_lt' hd_lt
  have hdisp_n : (UInt64.ofNat (maxGossipClockDisparity m a)).toNat = maxGossipClockDisparity m a :=
    UInt64.toNat_ofNat_of_lt' hdisp_lt
  have hlatest_64 : a.current_time_ms + maxGossipClockDisparity m a < 2 ^ 64 := by
    have := hlatest_lt; unfold latestTime at this; omega
  have hadd_ok :
      EthLib.Base.Uint64.addChecked (UInt64.ofNat a.current_time_ms)
        (UInt64.ofNat (maxGossipClockDisparity m a)) =
        .ok (UInt64.ofNat a.current_time_ms + UInt64.ofNat (maxGossipClockDisparity m a)) := by
    simp [EthLib.Base.Uint64.addChecked, ht_n, hdisp_n, hlatest_64]
  have hsum_n :
      (UInt64.ofNat a.current_time_ms + UInt64.ofNat (maxGossipClockDisparity m a)).toNat =
        latestTime m a := by
    rw [UInt64.toNat_add, ht_n, hdisp_n, Nat.mod_eq_of_lt hlatest_64]; rfl
  have hcfg_disp : (configAt m a).MAXIMUM_GOSSIP_CLOCK_DISPARITY =
      UInt64.ofNat (maxGossipClockDisparity m a) := rfl
  have hcfg_slot : (configAt m a).SLOT_DURATION_MS =
      UInt64.ofNat (slotDurationMs m a) := rfl
  have hstore_gen : (storeAt m a).genesisTimeMs =
      UInt64.ofNat (genesisTimeMs m a) := rfl
  unfold ref EthLib.Consensus.Store.isFutureSlot EthLib.Consensus.isFutureSlotAt
  rw [hcfg_disp, hstore_gen]
  simp only [Bind.bind, Except.bind, Except.mapError, hadd_ok]
  by_cases hlt_g : latestTime m a < genesisTimeMs m a
  · have hlt_u : UInt64.ofNat a.current_time_ms + UInt64.ofNat (maxGossipClockDisparity m a) <
        UInt64.ofNat (genesisTimeMs m a) := by
      change (UInt64.ofNat a.current_time_ms + UInt64.ofNat (maxGossipClockDisparity m a)).toNat <
        (UInt64.ofNat (genesisTimeMs m a)).toNat
      rw [hsum_n, hg_n]; exact hlt_g
    have hsat_lt : latestTime m a < slotTimeSat m a := by
      unfold slotTimeSat; omega
    simp [hlt_u, hsat_lt, pure, Except.pure]
  · have hnot_u : ¬(UInt64.ofNat a.current_time_ms + UInt64.ofNat (maxGossipClockDisparity m a) <
        UInt64.ofNat (genesisTimeMs m a)) := by
      change ¬((UInt64.ofNat a.current_time_ms + UInt64.ofNat (maxGossipClockDisparity m a)).toNat <
        (UInt64.ofNat (genesisTimeMs m a)).toNat)
      rw [hsum_n, hg_n]; exact hlt_g
    have hle_u : UInt64.ofNat (genesisTimeMs m a) ≤
        UInt64.ofNat a.current_time_ms + UInt64.ofNat (maxGossipClockDisparity m a) := by
      change (UInt64.ofNat (genesisTimeMs m a)).toNat ≤
        (UInt64.ofNat a.current_time_ms + UInt64.ofNat (maxGossipClockDisparity m a)).toNat
      rw [hsum_n, hg_n]; omega
    have hsub_ok :
        EthLib.Base.Uint64.subChecked
          (UInt64.ofNat a.current_time_ms + UInt64.ofNat (maxGossipClockDisparity m a))
          (UInt64.ofNat (genesisTimeMs m a)) =
          .ok ((UInt64.ofNat a.current_time_ms + UInt64.ofNat (maxGossipClockDisparity m a)) -
            UInt64.ofNat (genesisTimeMs m a)) := by
      simp [EthLib.Base.Uint64.subChecked, hle_u]
    have hd_ne : UInt64.ofNat (slotDurationMs m a) ≠ 0 := by
      intro h0
      apply hd_nz
      have h0' := congrArg UInt64.toNat h0
      simpa [hd_n] using h0'
    have hdiv_ok :
        EthLib.Base.Uint64.divChecked
          ((UInt64.ofNat a.current_time_ms + UInt64.ofNat (maxGossipClockDisparity m a)) -
            UInt64.ofNat (genesisTimeMs m a))
          (UInt64.ofNat (slotDurationMs m a)) =
          .ok (((UInt64.ofNat a.current_time_ms + UInt64.ofNat (maxGossipClockDisparity m a)) -
            UInt64.ofNat (genesisTimeMs m a)) / UInt64.ofNat (slotDurationMs m a)) := by
      simp [EthLib.Base.Uint64.divChecked, hd_ne]
    have hdiff_n :
        ((UInt64.ofNat a.current_time_ms + UInt64.ofNat (maxGossipClockDisparity m a)) -
          UInt64.ofNat (genesisTimeMs m a)).toNat = latestTime m a - genesisTimeMs m a := by
      rw [UInt64.toNat_sub_of_le _ _ hle_u, hsum_n, hg_n]
    have hdiv_n :
        (((UInt64.ofNat a.current_time_ms + UInt64.ofNat (maxGossipClockDisparity m a)) -
          UInt64.ofNat (genesisTimeMs m a)) / UInt64.ofNat (slotDurationMs m a)).toNat =
          (latestTime m a - genesisTimeMs m a) / slotDurationMs m a := by
      rw [UInt64.toNat_div, hdiff_n, hd_n]
    simp only [hnot_u, ↓reduceIte, EthLib.Consensus.computeSlotAtTimeMs, hcfg_slot, hsub_ok, hdiv_ok, Bind.bind, Except.bind, pure, Except.pure]
    have hlt_iff :
        (((UInt64.ofNat a.current_time_ms + UInt64.ofNat (maxGossipClockDisparity m a)) -
          UInt64.ofNat (genesisTimeMs m a)) / UInt64.ofNat (slotDurationMs m a) <
          UInt64.ofNat a.slot) ↔
          latestTime m a < slotTimeSat m a := by
      change (((UInt64.ofNat a.current_time_ms + UInt64.ofNat (maxGossipClockDisparity m a)) -
        UInt64.ofNat (genesisTimeMs m a)) / UInt64.ofNat (slotDurationMs m a)).toNat <
        (UInt64.ofNat a.slot).toNat ↔ _
      rw [hdiv_n, hs_n]
      have hd_pos : 0 < slotDurationMs m a := Nat.pos_of_ne_zero hd_nz
      rw [Nat.div_lt_iff_lt_mul hd_pos]
      unfold slotTimeSat
      omega
    simp [hlt_iff]

/-- Caller must:
- `store` points to an 8-byte aligned, non-wrapping `Store` buffer of at least `STORE_FIXED` (`2224`) bytes.
- `slot` and `current_time_ms` fit in unsigned 64-bit integers (`< 2 ^ 64`).
- `store.config.SLOT_DURATION_MS` is nonzero.
- `current_time_ms + store.config.MAXIMUM_GOSSIP_CLOCK_DISPARITY < 2 ^ 64 - 1`. -/
def entry (m : Memory) (a : Args) : Prop :=
  a.store % 8 = 0 ∧ Fits a.store STORE_FIXED ∧
  a.slot < 2 ^ 64 ∧ a.current_time_ms < 2 ^ 64 ∧
  slotDurationMs m a ≠ 0 ∧
  latestTime m a < 2 ^ 64 - 1

def readable (_ : Memory) (a : Args) (p : Address) : Prop :=
  Within a.store STORE_FIXED p

def writable (_ : Memory) (_ : Args) (_ : Address) : Prop :=
  False

def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  (∀ p, m' p = m p) ∧
  ∃ b : Bool, ref m a = .ok b ∧ status = if b then 1 else 0

theorem result_iff {m : Memory} {a : Args} {status : Nat} {m' : Memory}
    (hent : entry m a) :
    result m a status m' ↔
      (∀ p, m' p = m p) ∧ status = if latestTime m a < slotTimeSat m a then 1 else 0 := by
  unfold result
  rw [ref_eq hent.2.2.1 hent.2.2.2.1 hent.2.2.2.2.1 hent.2.2.2.2.2]
  simp

/-- Documented stack bound per ISA (`docs/reference/networking.md`). -/
def stackBytes : Isa → Nat
  | .x86_64 => 8
  | .arm64 => 0
  | .riscv64 => 0

/-- ISA-independent contract for `lantern_is_future_slot` (`docs/reference/networking.md`, Role L1).
`lantern_is_future_slot(store, slot, current_time_ms) -> flag` returns `0`/`1` in the integer
return register rather than a `LANTERN_OK`/`LANTERN_BUFFER_TOO_SMALL` status code;
`sufficient := False` reflects that no `BUFFER_TOO_SMALL` status contract applies
(`ARCHITECTURE.md` section 8). -/
def spec : Spec Args where
  name := "lantern_is_future_slot"
  entry := entry
  readable := readable
  writable := writable
  state _ _ _ := False
  resourceFootprint _ _ _ := False
  result := result
  sufficient _ _ := False
  secret _ _ _ := False
  callees := []
  effects _ _ _ effs := effs = []
  stackBound isa _ _ := stackBytes isa

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro _ _ _ _ _ hs _
  cases hs

end Lantern.Reference.IsFutureSlot
