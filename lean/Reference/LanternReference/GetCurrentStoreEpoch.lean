import EthLib.Consensus.ForkChoice.Store
import LanternReference.Common

/-!
EthLib-backed reference and ISA-independent `Lantern.Contract.Spec` for
`lantern_get_current_store_epoch` (`docs/reference/fork-choice.md`, `Role: L1`,
`ARCHITECTURE.md` sections 3, 6, 8).

Computes `compute_epoch_at_slot(get_current_slot(store))`, i.e.,
`((store.time_ms - store.genesis_time_ms) // store.config.SLOT_DURATION_MS) // SLOTS_PER_EPOCH`,
using `EthLib.Consensus.Store.getCurrentStoreEpoch`, parameterized over `mainnet`
(`SLOTS_PER_EPOCH = 32`, `LOG2_SLOTS_PER_EPOCH = 5`) and `minimal`
(`SLOTS_PER_EPOCH = 8`, `LOG2_SLOTS_PER_EPOCH = 3`).
Returns `Status.OK` (`0`) and writes the epoch to `out` when `store.genesis_time_ms ≤ store.time_ms`,
or returns `Status.INVALID_OVERFLOW` (`4`) without writing `out` when `store.time_ms < store.genesis_time_ms`.
-/
namespace Lantern.Reference.GetCurrentStoreEpoch

open Lantern.Reference
open Lantern.Contract
open Lantern.Models

/-- Field byte offsets in `Store` and `Config` (`include/lantern.inc`). -/
def STORE_TIME_MS_OFFSET : Nat := 8
def STORE_GENESIS_TIME_MS_OFFSET : Nat := 16
def STORE_CONFIG_OFFSET : Nat := 296
def CONFIG_SLOT_DURATION_MS_OFFSET : Nat := 120
def STORE_SLOT_DURATION_MS_OFFSET : Nat := STORE_CONFIG_OFFSET + CONFIG_SLOT_DURATION_MS_OFFSET
def CONFIG_SIZE : Nat := 1928
def STORE_FIXED : Nat := STORE_CONFIG_OFFSET + CONFIG_SIZE

/-- ABI and preset arguments for `lantern_get_current_store_epoch(store, out)`. -/
structure Args where
  preset : Preset
  store : Nat
  out : Nat
  deriving DecidableEq, Repr

/-- Pointer arguments in core ABI order (`store`, `out`). -/
def argsList (a : Args) : List Nat := [a.store, a.out]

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

/-- `store.time_ms` read at offset `8`. -/
def timeMs (m : Memory) (a : Args) : Nat :=
  u64At m (a.store + STORE_TIME_MS_OFFSET)

/-- `store.genesis_time_ms` read at offset `16`. -/
def genesisTimeMs (m : Memory) (a : Args) : Nat :=
  u64At m (a.store + STORE_GENESIS_TIME_MS_OFFSET)

/-- `store.config.SLOT_DURATION_MS` read at offset `416` (`0x1a0`). -/
def slotDurationMs (m : Memory) (a : Args) : Nat :=
  u64At m (a.store + STORE_SLOT_DURATION_MS_OFFSET)

theorem timeMs_lt (m : Memory) (a : Args) : timeMs m a < 2 ^ 64 := u64At_lt m _
theorem genesisTimeMs_lt (m : Memory) (a : Args) : genesisTimeMs m a < 2 ^ 64 := u64At_lt m _
theorem slotDurationMs_lt (m : Memory) (a : Args) : slotDurationMs m a < 2 ^ 64 := u64At_lt m _

/-- Construct an `EthLib.Consensus.Config` carrying `SLOT_DURATION_MS` from `store.config`. -/
def configAt (m : Memory) (a : Args) : EthLib.Consensus.Config :=
  { EthLib.Consensus.Config.mainnet with
    SLOT_DURATION_MS := UInt64.ofNat (slotDurationMs m a) }

private def zeroRoot : EthLib.Consensus.Root := Vector.replicate 32 0
private def zeroCheckpoint : EthLib.Consensus.Checkpoint := ⟨0, zeroRoot⟩

/-- Construct an `EthLib.Consensus.Store` carrying `timeMs` and `genesisTimeMs` from memory. -/
def storeAt (m : Memory) (a : Args) :
    EthLib.Consensus.Store (toEthLibPreset a.preset) .phase0 where
  timeMs := UInt64.ofNat (timeMs m a)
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

@[simp] private theorem configAt_slotDurationMs (m : Memory) (a : Args) :
    (configAt m a).SLOT_DURATION_MS = UInt64.ofNat (slotDurationMs m a) := rfl

@[simp] private theorem storeAt_timeMs (m : Memory) (a : Args) :
    (storeAt m a).timeMs = UInt64.ofNat (timeMs m a) := rfl

@[simp] private theorem storeAt_genesisTimeMs (m : Memory) (a : Args) :
    (storeAt m a).genesisTimeMs = UInt64.ofNat (genesisTimeMs m a) := rfl

/-- EthLib reference result for `lantern_get_current_store_epoch`. -/
def ref (m : Memory) (a : Args) : Except EthLib.Consensus.ForkChoiceError Nat :=
  (EthLib.Consensus.Store.getCurrentStoreEpoch
    (configAt m a) (storeAt m a)).map UInt64.toNat

private theorem uint64_ofNat_toNat_eq (n : Nat) (h : n < 2 ^ 64) :
    (UInt64.ofNat n).toNat = n :=
  UInt64.toNat_ofNat_of_lt' h

theorem ref_eq_underflow {m : Memory} {a : Args}
    (hlt : timeMs m a < genesisTimeMs m a) :
    ref m a = .error (.arith (.underflow (UInt64.ofNat (timeMs m a)) (UInt64.ofNat (genesisTimeMs m a)))) := by
  have hnot : ¬ (UInt64.ofNat (genesisTimeMs m a) ≤ UInt64.ofNat (timeMs m a)) := by
    intro hle
    have hnat : (UInt64.ofNat (genesisTimeMs m a)).toNat ≤ (UInt64.ofNat (timeMs m a)).toNat :=
      UInt64.le_iff_toNat_le.mp hle
    rw [uint64_ofNat_toNat_eq _ (genesisTimeMs_lt m a), uint64_ofNat_toNat_eq _ (timeMs_lt m a)] at hnat
    omega
  unfold ref EthLib.Consensus.Store.getCurrentStoreEpoch
    EthLib.Consensus.Store.getCurrentSlot EthLib.Consensus.computeSlotAtTimeMs
    EthLib.Base.Uint64.subChecked
  simp only [storeAt_timeMs, storeAt_genesisTimeMs, hnot, ↓reduceIte]
  rfl

theorem ref_eq_ok {m : Memory} {a : Args}
    (hle : genesisTimeMs m a ≤ timeMs m a) (hnz : 0 < slotDurationMs m a) :
    ref m a = .ok (((timeMs m a - genesisTimeMs m a) / slotDurationMs m a) >>> log2SlotsPerEpoch a.preset) := by
  have hle_u64 : UInt64.ofNat (genesisTimeMs m a) ≤ UInt64.ofNat (timeMs m a) := by
    rw [UInt64.le_iff_toNat_le, uint64_ofNat_toNat_eq _ (genesisTimeMs_lt m a),
      uint64_ofNat_toNat_eq _ (timeMs_lt m a)]
    exact hle
  have hne_u64 : UInt64.ofNat (slotDurationMs m a) ≠ 0 := by
    intro h0
    have := congrArg UInt64.toNat h0
    rw [uint64_ofNat_toNat_eq _ (slotDurationMs_lt m a), UInt64.toNat_zero] at this
    omega
  have hsub_toNat : (UInt64.ofNat (timeMs m a) - UInt64.ofNat (genesisTimeMs m a)).toNat =
      timeMs m a - genesisTimeMs m a := by
    rw [UInt64.toNat_sub_of_le _ _ hle_u64,
      uint64_ofNat_toNat_eq _ (timeMs_lt m a),
      uint64_ofNat_toNat_eq _ (genesisTimeMs_lt m a)]
  have hdiv_toNat : ((UInt64.ofNat (timeMs m a) - UInt64.ofNat (genesisTimeMs m a)) /
      UInt64.ofNat (slotDurationMs m a)).toNat =
      (timeMs m a - genesisTimeMs m a) / slotDurationMs m a := by
    rw [UInt64.toNat_div, hsub_toNat, uint64_ofNat_toNat_eq _ (slotDurationMs_lt m a)]
  unfold ref EthLib.Consensus.Store.getCurrentStoreEpoch
    EthLib.Consensus.Store.getCurrentSlot EthLib.Consensus.computeSlotAtTimeMs
    EthLib.Base.Uint64.subChecked EthLib.Base.Uint64.divChecked
    EthLib.Consensus.computeEpochAtSlot
  simp only [storeAt_timeMs, storeAt_genesisTimeMs, configAt_slotDurationMs,
    hle_u64, hne_u64, ↓reduceIte, Except.mapError, Except.map, bind, Except.bind, pure, Except.pure]
  rw [UInt64.toNat_div, hdiv_toNat, Nat.shiftRight_eq_div_pow]
  cases a.preset <;> rfl

theorem epochVal_lt (m : Memory) (a : Args) :
    ((timeMs m a - genesisTimeMs m a) / slotDurationMs m a) >>> log2SlotsPerEpoch a.preset < 2 ^ 64 := by
  have ht := timeMs_lt m a
  have hdiv : (timeMs m a - genesisTimeMs m a) / slotDurationMs m a ≤ timeMs m a - genesisTimeMs m a :=
    Nat.div_le_self _ _
  rw [Nat.shiftRight_eq_div_pow]
  have hsh : ((timeMs m a - genesisTimeMs m a) / slotDurationMs m a) / 2 ^ log2SlotsPerEpoch a.preset ≤
      (timeMs m a - genesisTimeMs m a) / slotDurationMs m a := Nat.div_le_self _ _
  omega

/-- Caller must:
- `store` points to an 8-byte aligned, non-wrapping `STORE_FIXED`-byte `Store` buffer.
- `out` points to an 8-byte aligned, non-wrapping 8-byte `u64` output buffer.
- `store` and `out` are byte-disjoint.
- `store.config.SLOT_DURATION_MS` is nonzero. -/
def entry (m : Memory) (a : Args) : Prop :=
  a.store % 8 = 0 ∧ Fits a.store STORE_FIXED ∧
  a.out % 8 = 0 ∧ Fits a.out 8 ∧
  Apart a.store STORE_FIXED a.out 8 ∧
  0 < slotDurationMs m a

def readable (_ : Memory) (a : Args) (p : Address) : Prop :=
  Within a.store STORE_FIXED p

def writable (_ : Memory) (a : Args) (p : Address) : Prop :=
  Within a.out 8 p

def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  match ref m a with
  | .ok epochVal => status = Status.OK ∧ HoldsU64 m' a.out epochVal
  | .error (.arith (.underflow _ _)) => status = Status.INVALID_OVERFLOW
  | .error (.arith .divisionByZero) => status = Status.INVALID_OVERFLOW
  | .error _ => False

theorem result_underflow {m : Memory} {a : Args} {status : Nat} {m' : Memory}
    (hlt : timeMs m a < genesisTimeMs m a) :
    result m a status m' ↔ status = Status.INVALID_OVERFLOW := by
  unfold result
  rw [ref_eq_underflow hlt]

theorem result_ok {m : Memory} {a : Args} {status : Nat} {m' : Memory}
    (hle : genesisTimeMs m a ≤ timeMs m a) (hnz : 0 < slotDurationMs m a) :
    result m a status m' ↔
      status = Status.OK ∧
      HoldsU64 m' a.out
        (((timeMs m a - genesisTimeMs m a) / slotDurationMs m a) >>> log2SlotsPerEpoch a.preset) := by
  unfold result
  rw [ref_eq_ok hle hnz]

/-- Documented stack bound per ISA (`docs/reference/fork-choice.md`). -/
def stackBytes : Isa → Nat
  | .x86_64 => 8
  | .arm64 => 0
  | .riscv64 => 0

/-- ISA-independent contract for `lantern_get_current_store_epoch`. -/
def spec : Spec Args where
  name := "lantern_get_current_store_epoch"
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
  intro m a s m' hent _ hres
  dsimp only [spec] at hres
  by_cases hlt : timeMs m a < genesisTimeMs m a
  · rw [result_underflow hlt] at hres
    rw [hres]; decide
  · have hle : genesisTimeMs m a ≤ timeMs m a := by omega
    rw [result_ok hle hent.2.2.2.2.2] at hres
    rw [hres.1]; decide

end Lantern.Reference.GetCurrentStoreEpoch
