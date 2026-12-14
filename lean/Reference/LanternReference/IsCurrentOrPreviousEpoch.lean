import EthLib.Consensus.Gossip.Seen
import LanternReference.Common
import LanternReference.IsWithinSlotRange

/-!
EthLib-backed reference and ISA-independent `Lantern.Contract.Spec` for
`lantern_is_current_or_previous_epoch` (`docs/reference/networking.md`, `Role: L1`,
all 8 forks `phase0..gloas` across `mainnet` and `minimal` presets).

Returns `1` when `current_time_ms` lies in epoch `epoch` or epoch `epoch + 1` with
`MAXIMUM_GOSSIP_CLOCK_DISPARITY` allowance on both ends, else `0`, backed by
`EthLib.Consensus.Store.isCurrentOrPreviousEpoch` and composing with callee
`lantern_is_within_slot_range`.
-/
namespace Lantern.Reference.IsCurrentOrPreviousEpoch

open Lantern.Reference
open Lantern.Contract
open Lantern.Models

/-- Reuse `Store` / `Config` field offsets and fixed size from `IsWithinSlotRange`. -/
abbrev STORE_GENESIS_TIME_MS := IsWithinSlotRange.STORE_GENESIS_TIME_MS
abbrev STORE_CONFIG := IsWithinSlotRange.STORE_CONFIG
abbrev CONFIG_SLOT_DURATION_MS := IsWithinSlotRange.CONFIG_SLOT_DURATION_MS
abbrev CONFIG_MAXIMUM_GOSSIP_CLOCK_DISPARITY :=
  IsWithinSlotRange.CONFIG_MAXIMUM_GOSSIP_CLOCK_DISPARITY
abbrev STORE_SLOT_DURATION_MS := IsWithinSlotRange.STORE_SLOT_DURATION_MS
abbrev STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY :=
  IsWithinSlotRange.STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY
abbrev CONFIG_SIZE := IsWithinSlotRange.CONFIG_SIZE
abbrev STORE_FIXED := IsWithinSlotRange.STORE_FIXED

/-- ABI and preset arguments for
`lantern_is_current_or_previous_epoch(store, epoch, current_time_ms)`. -/
structure Args where
  preset : Preset
  store : Nat
  epoch : Nat
  current_time_ms : Nat
  deriving DecidableEq, Repr

/-- Core ABI argument values in register order (`store`, `epoch`, `current_time_ms`). -/
def argsList (a : Args) : List Nat :=
  [a.store, a.epoch, a.current_time_ms]

/-- Map `Lantern.Models.Preset` to `EthLib.Consensus.Preset`. -/
def toEthLibPreset : Preset → EthLib.Consensus.Preset
  | .mainnet => EthLib.Consensus.Preset.mainnet
  | .minimal => EthLib.Consensus.Preset.minimal

/-- `LOG2_SLOTS_PER_EPOCH` per build preset (`include/{mainnet,minimal}/preset.inc`). -/
def log2SlotsPerEpoch : Preset → Nat
  | .mainnet => 5
  | .minimal => 3

/-- `SLOTS_PER_EPOCH` per build preset (`32` on `mainnet`, `8` on `minimal`). -/
def slotsPerEpoch (p : Preset) : Nat :=
  (toEthLibPreset p).SLOTS_PER_EPOCH.toNat

theorem slotsPerEpoch_eq_pow (p : Preset) :
    slotsPerEpoch p = 2 ^ log2SlotsPerEpoch p := by
  cases p <;> rfl

theorem slotsPerEpoch_pos (p : Preset) : 0 < slotsPerEpoch p := by
  cases p <;> decide

/-- `Store` field readers at `store` address. -/
def genesisTimeMs (m : Memory) (store : Nat) : Nat :=
  u64At m (store + STORE_GENESIS_TIME_MS)

def slotDurationMs (m : Memory) (store : Nat) : Nat :=
  u64At m (store + STORE_SLOT_DURATION_MS)

def disparity (m : Memory) (store : Nat) : Nat :=
  u64At m (store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY)

theorem genesisTimeMs_lt (m : Memory) (store : Nat) : genesisTimeMs m store < 2 ^ 64 :=
  IsWithinSlotRange.u64At_lt m _

theorem slotDurationMs_lt (m : Memory) (store : Nat) : slotDurationMs m store < 2 ^ 64 :=
  IsWithinSlotRange.u64At_lt m _

theorem disparity_lt (m : Memory) (store : Nat) : disparity m store < 2 ^ 64 :=
  IsWithinSlotRange.u64At_lt m _

/-- Construct an `EthLib.Consensus.Config` carrying `SLOT_DURATION_MS` and
`MAXIMUM_GOSSIP_CLOCK_DISPARITY`. -/
def configAt (m : Memory) (a : Args) : EthLib.Consensus.Config :=
  { EthLib.Consensus.Config.mainnet with
    SLOT_DURATION_MS := UInt64.ofNat (slotDurationMs m a.store)
    MAXIMUM_GOSSIP_CLOCK_DISPARITY := UInt64.ofNat (disparity m a.store) }

/-- Construct an `EthLib.Consensus.Store` carrying `genesisTimeMs` at `a.preset`. -/
def storeAt (m : Memory) (a : Args) :
    EthLib.Consensus.Store (toEthLibPreset a.preset) .phase0 where
  timeMs := 0
  genesisTimeMs := UInt64.ofNat (genesisTimeMs m a.store)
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

private theorem configAt_slotDurationMs (m : Memory) (a : Args) :
    (configAt m a).SLOT_DURATION_MS = UInt64.ofNat (slotDurationMs m a.store) := rfl

private theorem configAt_disparity (m : Memory) (a : Args) :
    (configAt m a).MAXIMUM_GOSSIP_CLOCK_DISPARITY = UInt64.ofNat (disparity m a.store) := rfl

private theorem storeAt_genesisTimeMs (m : Memory) (a : Args) :
    (storeAt m a).genesisTimeMs = UInt64.ofNat (genesisTimeMs m a.store) := rfl

/-- EthLib reference result for `lantern_is_current_or_previous_epoch`. -/
def ref (m : Memory) (a : Args) : Except EthLib.Consensus.ForkChoiceError Bool :=
  (storeAt m a).isCurrentOrPreviousEpoch (configAt m a)
    (UInt64.ofNat a.epoch) (UInt64.ofNat a.current_time_ms)

/-- Natural-number semantics of `is_within_epoch(epoch)` using `IsWithinSlotRange`. -/
def isWithinEpochNat (m : Memory) (p : Preset) (store ep current_time_ms : Nat) : Bool :=
  IsWithinSlotRange.isWithinSlotRangeNat m
    ⟨store, ep * slotsPerEpoch p, slotsPerEpoch p - 1, current_time_ms⟩

/-- Natural-number semantics of `lantern_is_current_or_previous_epoch`:
`isWithinEpochNat(epoch) || isWithinEpochNat(epoch + 1)`. -/
def isCurrentOrPreviousEpochNat (m : Memory) (a : Args) : Bool :=
  isWithinEpochNat m a.preset a.store a.epoch a.current_time_ms ||
  isWithinEpochNat m a.preset a.store (a.epoch + 1) a.current_time_ms

private theorem uint64_ofNat_toNat_eq (n : Nat) (h : n < 2 ^ 64) :
    (UInt64.ofNat n).toNat = n :=
  UInt64.toNat_ofNat_of_lt' h

private theorem addChecked_ok_iff {x y z : UInt64} :
    EthLib.Base.Uint64.addChecked x y = .ok z ↔ x.toNat + y.toNat < 2 ^ 64 ∧ z = x + y := by
  unfold EthLib.Base.Uint64.addChecked
  by_cases h : x.toNat + y.toNat < 2 ^ 64 <;> simp [h, eq_comm]

private theorem mulChecked_ok_iff {x y z : UInt64} :
    EthLib.Base.Uint64.mulChecked x y = .ok z ↔ x.toNat * y.toNat < 2 ^ 64 ∧ z = x * y := by
  unfold EthLib.Base.Uint64.mulChecked
  by_cases h : x.toNat * y.toNat < 2 ^ 64 <;> simp [h, eq_comm]

private theorem subChecked_ok_iff {x y z : UInt64} :
    EthLib.Base.Uint64.subChecked x y = .ok z ↔ y ≤ x ∧ z = x - y := by
  unfold EthLib.Base.Uint64.subChecked
  by_cases h : y ≤ x <;> simp [h, eq_comm]

private theorem storeAt_isWithinSlotRange_eq_mainnet
    (m : Memory) (a : Args) (slot range cur : UInt64) :
    (storeAt m a).isWithinSlotRange (configAt m a) slot range cur =
      (IsWithinSlotRange.storeAt m ⟨a.store, slot.toNat, range.toNat, cur.toNat⟩).isWithinSlotRange
        (IsWithinSlotRange.configAt m ⟨a.store, slot.toNat, range.toNat, cur.toNat⟩)
        slot range cur := by
  rfl

private theorem isWithinEpoch_ok_iff_nat
    {m : Memory} {a : Args} {ep : UInt64} (hcur : a.current_time_ms < 2 ^ 64)
    {b : Bool}
    (hok : (storeAt m a).isWithinEpoch (configAt m a) ep (UInt64.ofNat a.current_time_ms) = .ok b) :
    b = isWithinEpochNat m a.preset a.store ep.toNat a.current_time_ms := by
  unfold EthLib.Consensus.Store.isWithinEpoch EthLib.Consensus.computeStartSlotAtEpoch at hok
  cases hmul : EthLib.Base.Uint64.mulChecked ep (toEthLibPreset a.preset).SLOTS_PER_EPOCH with
  | error e => simp [hmul, bind, Except.bind, Except.mapError] at hok
  | ok start =>
    obtain ⟨hmul_lt, rfl⟩ := mulChecked_ok_iff.mp hmul
    have hspe_pos : 1 ≤ (toEthLibPreset a.preset).SLOTS_PER_EPOCH.toNat := by
      cases a.preset <;> decide
    have hstart_nat : (ep * (toEthLibPreset a.preset).SLOTS_PER_EPOCH).toNat =
        ep.toNat * slotsPerEpoch a.preset := by
      rw [UInt64.toNat_mul, Nat.mod_eq_of_lt hmul_lt]; rfl
    have hsub : EthLib.Base.Uint64.subChecked (toEthLibPreset a.preset).SLOTS_PER_EPOCH 1 =
        .ok ((toEthLibPreset a.preset).SLOTS_PER_EPOCH - 1) := by
      apply subChecked_ok_iff.mpr
      exact ⟨UInt64.le_iff_toNat_le.mpr (by simpa using hspe_pos), rfl⟩
    have hrange_nat : ((toEthLibPreset a.preset).SLOTS_PER_EPOCH - 1).toNat =
        slotsPerEpoch a.preset - 1 := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simpa using hspe_pos))]
      rfl
    simp only [hmul, hsub, bind, Except.bind, Except.mapError] at hok
    rw [storeAt_isWithinSlotRange_eq_mainnet] at hok
    have hslot_lt : (ep * (toEthLibPreset a.preset).SLOTS_PER_EPOCH).toNat < 2 ^ 64 :=
      (ep * (toEthLibPreset a.preset).SLOTS_PER_EPOCH).toBitVec.isLt
    have hrg_lt : ((toEthLibPreset a.preset).SLOTS_PER_EPOCH - 1).toNat < 2 ^ 64 :=
      ((toEthLibPreset a.preset).SLOTS_PER_EPOCH - 1).toBitVec.isLt
    have hok' : IsWithinSlotRange.ref m
        ⟨a.store, (ep * (toEthLibPreset a.preset).SLOTS_PER_EPOCH).toNat,
          ((toEthLibPreset a.preset).SLOTS_PER_EPOCH - 1).toNat, a.current_time_ms⟩ = .ok b := by
      unfold IsWithinSlotRange.ref
      rw [← uint64_ofNat_toNat_eq a.current_time_ms hcur]
      simpa only [UInt64.ofNat_toNat] using hok
    have hnat := IsWithinSlotRange.ref_eq_when_ok hslot_lt hrg_lt hcur hok'
    rw [hstart_nat, hrange_nat] at hnat
    exact hnat

theorem ref_eq_when_ok {m : Memory} {a : Args}
    (hep : a.epoch < 2 ^ 64) (hcur : a.current_time_ms < 2 ^ 64)
    {b : Bool} (hok : ref m a = .ok b) :
    b = isCurrentOrPreviousEpochNat m a := by
  unfold ref EthLib.Consensus.Store.isCurrentOrPreviousEpoch at hok
  cases hc : (storeAt m a).isWithinEpoch (configAt m a) (UInt64.ofNat a.epoch)
      (UInt64.ofNat a.current_time_ms) with
  | error e => simp [hc, bind, Except.bind] at hok
  | ok b1 =>
    simp only [hc, bind, Except.bind] at hok
    cases ha : EthLib.Base.Uint64.addChecked (UInt64.ofNat a.epoch) 1 with
    | error e => simp [ha, Except.mapError] at hok
    | ok next =>
      obtain ⟨hnext_lt, rfl⟩ := addChecked_ok_iff.mp ha
      simp only [ha, Except.mapError] at hok
      cases hp : (storeAt m a).isWithinEpoch (configAt m a) (UInt64.ofNat a.epoch + 1)
          (UInt64.ofNat a.current_time_ms) with
      | error e => simp [hp] at hok
      | ok b2 =>
        simp only [hp, pure, Except.pure, Except.ok.injEq] at hok
        subst hok
        have hb1 := isWithinEpoch_ok_iff_nat hcur hc
        have hb2 := isWithinEpoch_ok_iff_nat hcur hp
        have hep_nat : (UInt64.ofNat a.epoch).toNat = a.epoch := uint64_ofNat_toNat_eq _ hep
        have hnext_nat : (UInt64.ofNat a.epoch + 1).toNat = a.epoch + 1 := by
          rw [UInt64.toNat_add, hep_nat, show (1 : UInt64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by rw [hep_nat, show (1 : UInt64).toNat = 1 from rfl] at hnext_lt; exact hnext_lt)]
        rw [hep_nat] at hb1
        rw [hnext_nat] at hb2
        unfold isCurrentOrPreviousEpochNat
        rw [hb1, hb2]

/-- Return value (`0` or `1`) matching `EthLib.Consensus.Store.isCurrentOrPreviousEpoch`
whenever it succeeds, and matching `isCurrentOrPreviousEpochNat m a` otherwise. -/
def expectedFlag (m : Memory) (a : Args) : Nat :=
  match ref m a with
  | .ok b => if b then 1 else 0
  | .error _ => if isCurrentOrPreviousEpochNat m a then 1 else 0

theorem expectedFlag_eq (m : Memory) (a : Args)
    (hep : a.epoch < 2 ^ 64) (hcur : a.current_time_ms < 2 ^ 64) :
    expectedFlag m a = if isCurrentOrPreviousEpochNat m a then 1 else 0 := by
  unfold expectedFlag
  cases h : ref m a with
  | ok b => rw [ref_eq_when_ok hep hcur h]
  | error _ => rfl

/-- Shifting right by `64 - log2SlotsPerEpoch p` is zero iff `ep * slotsPerEpoch p < 2^64`. -/
theorem shift_zero_iff_mul_lt {p : Preset} {ep : Nat} (_hep : ep < 2 ^ 64) :
    ep >>> (64 - log2SlotsPerEpoch p) = 0 ↔ ep * slotsPerEpoch p < 2 ^ 64 := by
  rw [slotsPerEpoch_eq_pow, Nat.shiftRight_eq_div_pow]
  have hlog : log2SlotsPerEpoch p ≤ 64 := by cases p <;> decide
  have hpow : 2 ^ (64 - log2SlotsPerEpoch p) * 2 ^ log2SlotsPerEpoch p = 2 ^ 64 := by
    rw [← Nat.pow_add, Nat.sub_add_cancel hlog]
  constructor
  · intro h
    have hlt : ep < 2 ^ (64 - log2SlotsPerEpoch p) :=
      Nat.lt_of_div_eq_zero (Nat.two_pow_pos _) h
    calc ep * 2 ^ log2SlotsPerEpoch p
        < 2 ^ (64 - log2SlotsPerEpoch p) * 2 ^ log2SlotsPerEpoch p :=
          Nat.mul_lt_mul_of_pos_right hlt (Nat.two_pow_pos _)
      _ = 2 ^ 64 := hpow
  · intro hmul
    have hlt : ep < 2 ^ (64 - log2SlotsPerEpoch p) := by
      by_cases h : ep < 2 ^ (64 - log2SlotsPerEpoch p)
      · exact h
      · exfalso
        have hle : 2 ^ (64 - log2SlotsPerEpoch p) ≤ ep := Nat.le_of_not_lt h
        have := Nat.mul_le_mul_right (2 ^ log2SlotsPerEpoch p) hle
        rw [hpow] at this
        omega
    exact Nat.div_eq_of_lt hlt

/-- When `ep * slotsPerEpoch p ≥ 2^64` and `slotDurationMs > 0` and
`current_time_ms + disparity < 2^64`, `isWithinEpochNat` is `false`. -/
theorem isWithinEpochNat_false_of_mul_ge
    {m : Memory} {p : Preset} {store ep cur : Nat}
    (hdur : 0 < slotDurationMs m store)
    (hclk : cur + disparity m store < 2 ^ 64)
    (hmul : 2 ^ 64 ≤ ep * slotsPerEpoch p) :
    isWithinEpochNat m p store ep cur = false := by
  unfold isWithinEpochNat IsWithinSlotRange.isWithinSlotRangeNat
  change decide (ep * slotsPerEpoch p * IsWithinSlotRange.slotDurationMs m ⟨store, ep * slotsPerEpoch p, slotsPerEpoch p - 1, cur⟩ +
      IsWithinSlotRange.genesisTimeMs m ⟨store, ep * slotsPerEpoch p, slotsPerEpoch p - 1, cur⟩ ≤
      cur + IsWithinSlotRange.disparity m ⟨store, ep * slotsPerEpoch p, slotsPerEpoch p - 1, cur⟩ ∧ _) = false
  have hdur' : 0 < IsWithinSlotRange.slotDurationMs m ⟨store, ep * slotsPerEpoch p, slotsPerEpoch p - 1, cur⟩ := hdur
  have hdisp' : IsWithinSlotRange.disparity m ⟨store, ep * slotsPerEpoch p, slotsPerEpoch p - 1, cur⟩ = disparity m store := rfl
  rw [hdisp']
  have hprod : 2 ^ 64 ≤ ep * slotsPerEpoch p * IsWithinSlotRange.slotDurationMs m ⟨store, ep * slotsPerEpoch p, slotsPerEpoch p - 1, cur⟩ := by
    calc 2 ^ 64 ≤ ep * slotsPerEpoch p := hmul
      _ = ep * slotsPerEpoch p * 1 := (Nat.mul_one _).symm
      _ ≤ ep * slotsPerEpoch p * IsWithinSlotRange.slotDurationMs m ⟨store, ep * slotsPerEpoch p, slotsPerEpoch p - 1, cur⟩ :=
        Nat.mul_le_mul_left _ hdur'
  simp only [decide_eq_false_iff_not, not_and]
  intro hle
  omega

/-- Connects the assembly's two-branch short-circuit evaluation of `IsWithinSlotRange.expectedFlag`
directly to `expectedFlag m a`. -/
theorem expectedFlag_eq_shortCircuit {m : Memory} {a : Args}
    (hep : a.epoch < 2 ^ 64) (hcur : a.current_time_ms < 2 ^ 64)
    (hdur : 0 < slotDurationMs m a.store)
    (hclk : a.current_time_ms + disparity m a.store < 2 ^ 64) :
    expectedFlag m a =
      if a.epoch * slotsPerEpoch a.preset < 2 ^ 64 then
        let f1 := IsWithinSlotRange.expectedFlag m
          ⟨a.store, a.epoch * slotsPerEpoch a.preset, slotsPerEpoch a.preset - 1, a.current_time_ms⟩
        if f1 ≠ 0 then f1
        else if a.epoch + 1 < 2 ^ 64 ∧ (a.epoch + 1) * slotsPerEpoch a.preset < 2 ^ 64 then
          IsWithinSlotRange.expectedFlag m
            ⟨a.store, (a.epoch + 1) * slotsPerEpoch a.preset, slotsPerEpoch a.preset - 1, a.current_time_ms⟩
        else 0
      else if a.epoch + 1 < 2 ^ 64 ∧ (a.epoch + 1) * slotsPerEpoch a.preset < 2 ^ 64 then
        IsWithinSlotRange.expectedFlag m
          ⟨a.store, (a.epoch + 1) * slotsPerEpoch a.preset, slotsPerEpoch a.preset - 1, a.current_time_ms⟩
      else 0 := by
  rw [expectedFlag_eq m a hep hcur]
  unfold isCurrentOrPreviousEpochNat
  have hspe : slotsPerEpoch a.preset - 1 < 2 ^ 64 := by cases a.preset <;> decide
  have hpos := slotsPerEpoch_pos a.preset
  by_cases hm1 : a.epoch * slotsPerEpoch a.preset < 2 ^ 64
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hm1)]
    have hf1 : IsWithinSlotRange.expectedFlag m
        ⟨a.store, a.epoch * slotsPerEpoch a.preset, slotsPerEpoch a.preset - 1, a.current_time_ms⟩ =
        if isWithinEpochNat m a.preset a.store a.epoch a.current_time_ms then 1 else 0 :=
      IsWithinSlotRange.expectedFlag_eq m _ hm1 hspe hcur
    change (if isWithinEpochNat m a.preset a.store a.epoch a.current_time_ms ||
        isWithinEpochNat m a.preset a.store (a.epoch + 1) a.current_time_ms then 1 else 0) =
      if IsWithinSlotRange.expectedFlag m
          ⟨a.store, a.epoch * slotsPerEpoch a.preset, slotsPerEpoch a.preset - 1, a.current_time_ms⟩ ≠ 0 then
        IsWithinSlotRange.expectedFlag m
          ⟨a.store, a.epoch * slotsPerEpoch a.preset, slotsPerEpoch a.preset - 1, a.current_time_ms⟩
      else if a.epoch + 1 < 2 ^ 64 ∧ (a.epoch + 1) * slotsPerEpoch a.preset < 2 ^ 64 then
        IsWithinSlotRange.expectedFlag m
          ⟨a.store, (a.epoch + 1) * slotsPerEpoch a.preset, slotsPerEpoch a.preset - 1, a.current_time_ms⟩
      else 0
    rw [hf1]
    cases isWithinEpochNat m a.preset a.store a.epoch a.current_time_ms
    · simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false]
      by_cases hm2 : a.epoch + 1 < 2 ^ 64 ∧ (a.epoch + 1) * slotsPerEpoch a.preset < 2 ^ 64
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hm2)]
        exact (IsWithinSlotRange.expectedFlag_eq m _ hm2.2 hspe hcur).symm
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hm2)]
        have hge : 2 ^ 64 ≤ (a.epoch + 1) * slotsPerEpoch a.preset := by
          by_cases h1 : a.epoch + 1 < 2 ^ 64
          · exact Nat.le_of_not_lt (fun hlt => hm2 ⟨h1, hlt⟩)
          · have : 2 ^ 64 ≤ a.epoch + 1 := Nat.le_of_not_lt h1
            exact Nat.le_trans this (Nat.le_mul_of_pos_right _ hpos)
        rw [isWithinEpochNat_false_of_mul_ge hdur hclk hge]; rfl
    · simp
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hm1)]
    have hw1 : isWithinEpochNat m a.preset a.store a.epoch a.current_time_ms = false :=
      isWithinEpochNat_false_of_mul_ge hdur hclk (Nat.le_of_not_lt hm1)
    have hge : 2 ^ 64 ≤ (a.epoch + 1) * slotsPerEpoch a.preset :=
      Nat.le_trans (Nat.le_of_not_lt hm1) (Nat.mul_le_mul_right _ (Nat.le_succ _))
    have hnot : ¬(a.epoch + 1 < 2 ^ 64 ∧ (a.epoch + 1) * slotsPerEpoch a.preset < 2 ^ 64) :=
      fun h => Nat.not_lt.mpr hge h.2
    rw [hw1, Bool.false_or, ite_eq_right_of_eq_false _ _ (eq_false hnot),
      isWithinEpochNat_false_of_mul_ge hdur hclk hge]
    rfl

/-- Caller must:
- `store` points to an 8-byte aligned, non-wrapping `STORE_FIXED`-byte (`2224`-byte) `Store` buffer.
- `epoch` and `current_time_ms` are 64-bit unsigned integers passed in ABI registers.
- `store.config.SLOT_DURATION_MS` is nonzero (`0 < slotDurationMs m a.store`).
- `current_time_ms + store.config.MAXIMUM_GOSSIP_CLOCK_DISPARITY < 2^64 - 1`. -/
def entry (m : Memory) (a : Args) : Prop :=
  a.store % 8 = 0 ∧ Fits a.store STORE_FIXED ∧
  a.epoch < 2 ^ 64 ∧ a.current_time_ms < 2 ^ 64 ∧
  0 < slotDurationMs m a.store ∧ a.current_time_ms + disparity m a.store < 2 ^ 64 - 1

/-- Declared readable footprint: the `STORE_FIXED`-byte `Store` buffer. -/
def readable (_ : Memory) (a : Args) (p : Address) : Prop :=
  Within a.store STORE_FIXED p

/-- Reference behaviour: returns `1` when `current_time_ms` is within epoch `epoch` or
epoch `epoch + 1` with `MAXIMUM_GOSSIP_CLOCK_DISPARITY` allowance, else `0`, in the
ABI integer return register. -/
def result (m : Memory) (a : Args) (status : Nat) (_m' : Memory) : Prop :=
  status = expectedFlag m a

/-- Documented stack bound per ISA (96-byte own frame + callee `lantern_is_within_slot_range`). -/
def stackBytes : Isa → Nat
  | .x86_64 => 104
  | .arm64 => 96
  | .riscv64 => 96

/-- ISA-independent contract for `lantern_is_current_or_previous_epoch`
(`docs/reference/networking.md`, Role L1). -/
def spec : Spec Args where
  name := "lantern_is_current_or_previous_epoch"
  entry := entry
  readable := readable
  writable := fun _ _ _ => False
  state := fun _ _ _ => False
  resourceFootprint := fun _ _ _ => False
  result := result
  sufficient := fun _ _ => False
  secret := fun _ _ _ => False
  callees := ["lantern_is_within_slot_range"]
  effects := fun _ _ _ effs => effs = []
  stackBound isa _ _ := stackBytes isa

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro _ _ _ _ _ hs _
  cases hs

end Lantern.Reference.IsCurrentOrPreviousEpoch
