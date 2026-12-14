import EthLib.Consensus.ForkChoice.Store
import LanternReference.Common

/-!
EthLib-backed reference and ISA-independent `Lantern.Contract.Spec` for
`lantern_get_current_slot` (`docs/reference/fork-choice.md`, `Role: L1`).

Computes `(store.time_ms - store.genesis_time_ms) // SLOT_DURATION_MS` using
`EthLib.Consensus.Store.getCurrentSlot`, returning
`Status.INVALID_OVERFLOW` (`4`) when `store.time_ms < store.genesis_time_ms`,
and `Status.OK` (`0`) with `out` holding the slot otherwise.
-/
namespace Lantern.Reference.GetCurrentSlot

open Lantern.Reference
open Lantern.Contract
open Lantern.Models

/-- `Store` and `Config` byte offsets and fixed size (`include/lantern.inc`). -/
def STORE_TIME_MS : Nat := 8
def STORE_GENESIS_TIME_MS : Nat := 16
def STORE_CONFIG : Nat := 296
def CONFIG_SLOT_DURATION_MS : Nat := 120
def STORE_SLOT_DURATION_MS : Nat := STORE_CONFIG + CONFIG_SLOT_DURATION_MS
def CONFIG_SIZE : Nat := 1928
def STORE_FIXED : Nat := STORE_CONFIG + CONFIG_SIZE

/-- ABI arguments for `lantern_get_current_slot(store, out)`. -/
structure Args where
  store : Nat
  out : Nat
  deriving DecidableEq, Repr

/-- Pointer arguments in core ABI order (`store`, `out`). -/
def argsList (a : Args) : List Nat := [a.store, a.out]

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

/-- `store.time_ms` read from `store` at byte offset `8`. -/
def timeMs (m : Memory) (a : Args) : Nat :=
  u64At m (a.store + STORE_TIME_MS)

/-- `store.genesis_time_ms` read from `store` at byte offset `16`. -/
def genesisTimeMs (m : Memory) (a : Args) : Nat :=
  u64At m (a.store + STORE_GENESIS_TIME_MS)

/-- `store.config.SLOT_DURATION_MS` read from `store` at byte offset `416`. -/
def slotDurationMs (m : Memory) (a : Args) : Nat :=
  u64At m (a.store + STORE_SLOT_DURATION_MS)

/-- Construct an `EthLib.Consensus.Config` carrying `SLOT_DURATION_MS`. -/
def configAt (m : Memory) (a : Args) : EthLib.Consensus.Config :=
  { EthLib.Consensus.Config.mainnet with
    SLOT_DURATION_MS := UInt64.ofNat (slotDurationMs m a) }

/-- Construct an `EthLib.Consensus.Store` carrying `timeMs` and `genesisTimeMs`. -/
def storeAt (m : Memory) (a : Args) : EthLib.Consensus.Store .mainnet .phase0 where
  timeMs := UInt64.ofNat (timeMs m a)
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

/-- EthLib reference result for `lantern_get_current_slot`. -/
def ref (m : Memory) (a : Args) : Except EthLib.Consensus.ForkChoiceError Nat :=
  (EthLib.Consensus.Store.getCurrentSlot (configAt m a) (storeAt m a)).map UInt64.toNat

theorem ref_eq_ok {m : Memory} {a : Args}
    (hle : genesisTimeMs m a ≤ timeMs m a) (hnz : slotDurationMs m a ≠ 0) :
    ref m a = .ok ((timeMs m a - genesisTimeMs m a) / slotDurationMs m a) := by
  have ht_lt : timeMs m a < 2 ^ 64 := u64At_lt m _
  have hg_lt : genesisTimeMs m a < 2 ^ 64 := u64At_lt m _
  have hd_lt : slotDurationMs m a < 2 ^ 64 := u64At_lt m _
  have ht : (UInt64.ofNat (timeMs m a)).toNat = timeMs m a :=
    UInt64.toNat_ofNat_of_lt' ht_lt
  have hg : (UInt64.ofNat (genesisTimeMs m a)).toNat = genesisTimeMs m a :=
    UInt64.toNat_ofNat_of_lt' hg_lt
  have hd : (UInt64.ofNat (slotDurationMs m a)).toNat = slotDurationMs m a :=
    UInt64.toNat_ofNat_of_lt' hd_lt
  have hle_u : UInt64.ofNat (genesisTimeMs m a) ≤ UInt64.ofNat (timeMs m a) := by
    change (UInt64.ofNat (genesisTimeMs m a)).toNat ≤ (UInt64.ofNat (timeMs m a)).toNat
    rw [hg, ht]; exact hle
  have hsub : EthLib.Base.Uint64.subChecked (UInt64.ofNat (timeMs m a)) (UInt64.ofNat (genesisTimeMs m a)) =
      .ok (UInt64.ofNat (timeMs m a) - UInt64.ofNat (genesisTimeMs m a)) := by
    simp [EthLib.Base.Uint64.subChecked, hle_u]
  have hd_ne : UInt64.ofNat (slotDurationMs m a) ≠ 0 := by
    intro h0
    apply hnz
    have h0' := congrArg UInt64.toNat h0
    simpa [hd] using h0'
  have hdiff_nat : (UInt64.ofNat (timeMs m a) - UInt64.ofNat (genesisTimeMs m a)).toNat =
      timeMs m a - genesisTimeMs m a := by
    rw [UInt64.toNat_sub_of_le _ _ hle_u, ht, hg]
  have hdiv_nat : ((UInt64.ofNat (timeMs m a) - UInt64.ofNat (genesisTimeMs m a)) /
      UInt64.ofNat (slotDurationMs m a)).toNat =
      (timeMs m a - genesisTimeMs m a) / slotDurationMs m a := by
    rw [UInt64.toNat_div, hdiff_nat, hd]
  unfold ref EthLib.Consensus.Store.getCurrentSlot EthLib.Consensus.computeSlotAtTimeMs
  change Except.map UInt64.toNat
    (Except.mapError EthLib.Consensus.ForkChoiceError.arith
      (EthLib.Base.Uint64.subChecked (UInt64.ofNat (timeMs m a)) (UInt64.ofNat (genesisTimeMs m a)) >>=
        fun d => EthLib.Base.Uint64.divChecked d (UInt64.ofNat (slotDurationMs m a)))) = _
  rw [hsub]
  simp only [Bind.bind, Except.bind, EthLib.Base.Uint64.divChecked, hd_ne, ↓reduceIte,
    Except.mapError, Except.map]
  rw [hdiv_nat]

theorem ref_eq_underflow {m : Memory} {a : Args}
    (hlt : timeMs m a < genesisTimeMs m a) :
    ref m a = .error (.arith (.underflow (UInt64.ofNat (timeMs m a)) (UInt64.ofNat (genesisTimeMs m a)))) := by
  have ht_lt : timeMs m a < 2 ^ 64 := u64At_lt m _
  have hg_lt : genesisTimeMs m a < 2 ^ 64 := u64At_lt m _
  have ht : (UInt64.ofNat (timeMs m a)).toNat = timeMs m a :=
    UInt64.toNat_ofNat_of_lt' ht_lt
  have hg : (UInt64.ofNat (genesisTimeMs m a)).toNat = genesisTimeMs m a :=
    UInt64.toNat_ofNat_of_lt' hg_lt
  have hnot : ¬(UInt64.ofNat (genesisTimeMs m a) ≤ UInt64.ofNat (timeMs m a)) := by
    change ¬((UInt64.ofNat (genesisTimeMs m a)).toNat ≤ (UInt64.ofNat (timeMs m a)).toNat)
    rw [hg, ht]; omega
  unfold ref EthLib.Consensus.Store.getCurrentSlot EthLib.Consensus.computeSlotAtTimeMs
  change Except.map UInt64.toNat
    (Except.mapError EthLib.Consensus.ForkChoiceError.arith
      (EthLib.Base.Uint64.subChecked (UInt64.ofNat (timeMs m a)) (UInt64.ofNat (genesisTimeMs m a)) >>=
        fun d => EthLib.Base.Uint64.divChecked d (UInt64.ofNat (slotDurationMs m a)))) = _
  simp [EthLib.Base.Uint64.subChecked, hnot, Bind.bind, Except.bind, Except.mapError, Except.map]

/-- Caller must:
- `store` points to an 8-byte aligned, non-wrapping `Store` buffer of at least `STORE_FIXED` (`2224`) bytes.
- `out` points to an 8-byte aligned, non-wrapping 8-byte `u64` output buffer.
- `store` (`2224` bytes) and `out` (`8` bytes) are byte-disjoint.
- `store.config.SLOT_DURATION_MS` is nonzero. -/
def entry (m : Memory) (a : Args) : Prop :=
  a.store % 8 = 0 ∧ Fits a.store STORE_FIXED ∧
  a.out % 8 = 0 ∧ Fits a.out 8 ∧
  Apart a.store STORE_FIXED a.out 8 ∧
  slotDurationMs m a ≠ 0

def readable (_m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.store STORE_FIXED p

def writable (_m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.out 8 p

def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  match ref m a with
  | .ok outVal => status = Status.OK ∧ HoldsU64 m' a.out outVal
  | .error (.arith (.underflow _ _)) => status = Status.INVALID_OVERFLOW
  | .error _ => False

theorem result_ok {m : Memory} {a : Args} {status : Nat} {m' : Memory}
    (hle : genesisTimeMs m a ≤ timeMs m a) (hnz : slotDurationMs m a ≠ 0) :
    result m a status m' ↔
      status = Status.OK ∧ HoldsU64 m' a.out ((timeMs m a - genesisTimeMs m a) / slotDurationMs m a) := by
  unfold result
  rw [ref_eq_ok hle hnz]

theorem result_underflow {m : Memory} {a : Args} {status : Nat} {m' : Memory}
    (hlt : timeMs m a < genesisTimeMs m a) :
    result m a status m' ↔ status = Status.INVALID_OVERFLOW := by
  unfold result
  rw [ref_eq_underflow hlt]

/-- Documented stack bound per ISA (`docs/reference/fork-choice.md`). -/
def stackBytes : Isa → Nat
  | .x86_64 => 8
  | .arm64 => 0
  | .riscv64 => 0

/-- ISA-independent contract for `lantern_get_current_slot`. -/
def spec : Spec Args where
  name := "lantern_get_current_slot"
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
  · rw [result_ok (by omega) hent.2.2.2.2.2] at hres
    rw [hres.1]; decide

end Lantern.Reference.GetCurrentSlot
