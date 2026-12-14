import EthLib.Consensus.Gossip.Seen
import LanternReference.Common

/-!
EthLib-backed reference and ISA-independent `Lantern.Contract.Spec` for
`lantern_is_past_slot` (`docs/reference/networking.md`, `Role: L1`, forks `fulu..gloas`).

`lantern_is_past_slot(store, slot, current_time_ms) -> flag` returns `1` in the
integer return register (`rax`/`x0`/`a0`) when `current_time_ms` is strictly after
`store.genesis_time_ms + slot * store.config.SLOT_DURATION_MS +
store.config.MAXIMUM_GOSSIP_CLOCK_DISPARITY`, and `0` otherwise (including when
`store.genesis_time_ms + slot * SLOT_DURATION_MS + MAXIMUM_GOSSIP_CLOCK_DISPARITY`
exceeds `2^64 - 1`).
-/
namespace Lantern.Reference.IsPastSlot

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

/-- ABI arguments for `lantern_is_past_slot(store, slot, current_time_ms) -> flag`. -/
structure Args where
  store : Nat
  slot : Nat
  current_time_ms : Nat
  deriving DecidableEq, Repr

/-- Register-order argument list in core ABI order (`store`, `slot`, `current_time_ms`). -/
def argsList (a : Args) : List Nat := [a.store, a.slot, a.current_time_ms]

theorem readLE_lt (m : Memory) (a : Nat) : ∀ w, readLE m a w < 256 ^ w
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

/-- `store.config.SLOT_DURATION_MS` read from `store` at byte offset `416` (`0x1a0`). -/
def slotDurationMs (m : Memory) (a : Args) : Nat :=
  u64At m (a.store + STORE_SLOT_DURATION_MS)

/-- `store.config.MAXIMUM_GOSSIP_CLOCK_DISPARITY` read from `store` at byte offset `640` (`0x280`). -/
def disparity (m : Memory) (a : Args) : Nat :=
  u64At m (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY)

theorem genesisTimeMs_lt (m : Memory) (a : Args) : genesisTimeMs m a < 2 ^ 64 := u64At_lt m _
theorem slotDurationMs_lt (m : Memory) (a : Args) : slotDurationMs m a < 2 ^ 64 := u64At_lt m _
theorem disparity_lt (m : Memory) (a : Args) : disparity m a < 2 ^ 64 := u64At_lt m _

/-- Construct an `EthLib.Consensus.Config` carrying `SLOT_DURATION_MS` and
`MAXIMUM_GOSSIP_CLOCK_DISPARITY` from `store.config`. -/
@[irreducible] def configAt (m : Memory) (a : Args) : EthLib.Consensus.Config :=
  { EthLib.Consensus.Config.mainnet with
    SLOT_DURATION_MS := UInt64.ofNat (slotDurationMs m a)
    MAXIMUM_GOSSIP_CLOCK_DISPARITY := UInt64.ofNat (disparity m a) }

private def zeroRoot : EthLib.Consensus.Root := Vector.replicate 32 0
private def zeroCheckpoint : EthLib.Consensus.Checkpoint := ⟨0, zeroRoot⟩

/-- Construct an `EthLib.Consensus.Store` carrying `genesisTimeMs` from memory. -/
@[irreducible] def storeAt (m : Memory) (a : Args) : EthLib.Consensus.Store .mainnet .phase0 where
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

private theorem configAt_slotDurationMs (m : Memory) (a : Args) :
    (configAt m a).SLOT_DURATION_MS = UInt64.ofNat (slotDurationMs m a) := by
  unfold configAt; rfl

private theorem configAt_disparity (m : Memory) (a : Args) :
    (configAt m a).MAXIMUM_GOSSIP_CLOCK_DISPARITY = UInt64.ofNat (disparity m a) := by
  unfold configAt; rfl

private theorem storeAt_genesisTimeMs (m : Memory) (a : Args) :
    (storeAt m a).genesisTimeMs = UInt64.ofNat (genesisTimeMs m a) := by
  unfold storeAt; rfl

/-- EthLib reference result for `lantern_is_past_slot`. -/
def ref (m : Memory) (a : Args) : Except EthLib.Consensus.ForkChoiceError Bool :=
  EthLib.Consensus.Store.isPastSlot (configAt m a) (storeAt m a)
    (UInt64.ofNat a.slot) (UInt64.ofNat a.current_time_ms)

/-- Natural-number semantics of `lantern_is_past_slot`:
`genesis_time_ms + slot * SLOT_DURATION_MS + MAXIMUM_GOSSIP_CLOCK_DISPARITY < current_time_ms`. -/
def isPastNat (m : Memory) (a : Args) : Bool :=
  decide (genesisTimeMs m a + a.slot * slotDurationMs m a + disparity m a < a.current_time_ms)

private theorem uint64_ofNat_toNat_eq (n : Nat) (h : n < 2 ^ 64) :
    (UInt64.ofNat n).toNat = n :=
  UInt64.toNat_ofNat_of_lt' h

private theorem addChecked_ok_iff {x y z : UInt64} :
    EthLib.Base.Uint64.addChecked x y = .ok z ↔ x.toNat + y.toNat < 2 ^ 64 ∧ z = x + y := by
  unfold EthLib.Base.Uint64.addChecked
  by_cases h : x.toNat + y.toNat < 2 ^ 64
  · simp [h, eq_comm]
  · simp [h]

private theorem mulChecked_ok_iff {x y z : UInt64} :
    EthLib.Base.Uint64.mulChecked x y = .ok z ↔ x.toNat * y.toNat < 2 ^ 64 ∧ z = x * y := by
  unfold EthLib.Base.Uint64.mulChecked
  by_cases h : x.toNat * y.toNat < 2 ^ 64
  · simp [h, eq_comm]
  · simp [h]

private theorem subChecked_ok_iff {x y z : UInt64} :
    EthLib.Base.Uint64.subChecked x y = .ok z ↔ y ≤ x ∧ z = x - y := by
  unfold EthLib.Base.Uint64.subChecked
  by_cases h : y ≤ x
  · simp [h, eq_comm]
  · simp [h]

private theorem divChecked_ok_iff {x y z : UInt64} :
    EthLib.Base.Uint64.divChecked x y = .ok z ↔ y ≠ 0 ∧ z = x / y := by
  unfold EthLib.Base.Uint64.divChecked
  by_cases h : y = 0
  · simp [h]
  · simp [h, eq_comm]

private theorem isFutureSlot_ok_true_imp_not_past
    {m : Memory} {a : Args} (hslot : a.slot < 2 ^ 64) (hcur : a.current_time_ms < 2 ^ 64)
    (hfut : EthLib.Consensus.Store.isFutureSlot (configAt m a) (storeAt m a)
      (UInt64.ofNat a.slot) (UInt64.ofNat a.current_time_ms) = .ok true) :
    isPastNat m a = false := by
  have hg : (UInt64.ofNat (genesisTimeMs m a)).toNat = genesisTimeMs m a :=
    uint64_ofNat_toNat_eq _ (genesisTimeMs_lt m a)
  have hd : (UInt64.ofNat (slotDurationMs m a)).toNat = slotDurationMs m a :=
    uint64_ofNat_toNat_eq _ (slotDurationMs_lt m a)
  have hdisp : (UInt64.ofNat (disparity m a)).toNat = disparity m a :=
    uint64_ofNat_toNat_eq _ (disparity_lt m a)
  have hs : (UInt64.ofNat a.slot).toNat = a.slot := uint64_ofNat_toNat_eq _ hslot
  have hc : (UInt64.ofNat a.current_time_ms).toNat = a.current_time_ms :=
    uint64_ofNat_toNat_eq _ hcur
  unfold EthLib.Consensus.Store.isFutureSlot EthLib.Consensus.isFutureSlotAt at hfut
  rw [configAt_disparity, storeAt_genesisTimeMs] at hfut
  cases hadd : EthLib.Base.Uint64.addChecked (UInt64.ofNat a.current_time_ms)
      (UInt64.ofNat (disparity m a)) with
  | error e =>
    simp [hadd, bind, Except.bind, Except.mapError] at hfut
  | ok latest =>
    obtain ⟨hclk, rfl⟩ := addChecked_ok_iff.mp hadd
    have hlatest_nat : (UInt64.ofNat a.current_time_ms + UInt64.ofNat (disparity m a)).toNat =
        a.current_time_ms + disparity m a := by
      rw [UInt64.toNat_add, hc, hdisp, Nat.mod_eq_of_lt (by rw [hc, hdisp] at hclk; exact hclk)]
    simp only [hadd, bind, Except.bind, pure, Except.pure, Except.mapError] at hfut
    by_cases hgen : UInt64.ofNat a.current_time_ms + UInt64.ofNat (disparity m a) <
        UInt64.ofNat (genesisTimeMs m a)
    · have hgen_nat : a.current_time_ms + disparity m a < genesisTimeMs m a := by
        change (UInt64.ofNat a.current_time_ms + UInt64.ofNat (disparity m a)).toNat <
          (UInt64.ofNat (genesisTimeMs m a)).toNat at hgen
        rw [hlatest_nat, hg] at hgen
        exact hgen
      unfold isPastNat
      simp [show ¬(genesisTimeMs m a + a.slot * slotDurationMs m a + disparity m a < a.current_time_ms) by omega]
    · simp only [hgen, ↓reduceIte] at hfut
      have hge_gen : genesisTimeMs m a ≤ a.current_time_ms + disparity m a := by
        change ¬((UInt64.ofNat a.current_time_ms + UInt64.ofNat (disparity m a)).toNat <
          (UInt64.ofNat (genesisTimeMs m a)).toNat) at hgen
        rw [hlatest_nat, hg] at hgen
        omega
      unfold EthLib.Consensus.computeSlotAtTimeMs at hfut
      rw [configAt_slotDurationMs] at hfut
      cases hsub : EthLib.Base.Uint64.subChecked
          (UInt64.ofNat a.current_time_ms + UInt64.ofNat (disparity m a))
          (UInt64.ofNat (genesisTimeMs m a)) with
      | error e => simp [hsub, bind, Except.bind] at hfut
      | ok diff =>
        obtain ⟨hle_u, rfl⟩ := subChecked_ok_iff.mp hsub
        simp only [hsub, bind, Except.bind] at hfut
        cases hdiv : EthLib.Base.Uint64.divChecked
            (UInt64.ofNat a.current_time_ms + UInt64.ofNat (disparity m a) -
              UInt64.ofNat (genesisTimeMs m a))
            (UInt64.ofNat (slotDurationMs m a)) with
        | error e => simp [hdiv] at hfut
        | ok q =>
          obtain ⟨hd0, rfl⟩ := divChecked_ok_iff.mp hdiv
          simp only [hdiv, Except.ok.injEq, decide_eq_true_eq] at hfut
          have hd_pos : 0 < slotDurationMs m a := by
            by_cases h0 : slotDurationMs m a = 0
            · exfalso
              apply hd0
              apply UInt64.eq_of_toBitVec_eq
              apply BitVec.eq_of_toNat_eq
              change (UInt64.ofNat (slotDurationMs m a)).toNat = 0
              rw [hd, h0]
            · omega
          have hsub_nat : (UInt64.ofNat a.current_time_ms + UInt64.ofNat (disparity m a) -
              UInt64.ofNat (genesisTimeMs m a)).toNat =
              a.current_time_ms + disparity m a - genesisTimeMs m a := by
            rw [UInt64.toNat_sub_of_le _ _ hle_u, hlatest_nat, hg]
          have hlt_slot : (a.current_time_ms + disparity m a - genesisTimeMs m a) /
              slotDurationMs m a < a.slot := by
            change ((_ : UInt64).toNat < (UInt64.ofNat a.slot).toNat) at hfut
            rw [UInt64.toNat_div, hsub_nat, hd, hs] at hfut
            exact hfut
          have hlt_mul : a.current_time_ms + disparity m a - genesisTimeMs m a <
              a.slot * slotDurationMs m a := by
            have hdiv_mod := Nat.div_add_mod (a.current_time_ms + disparity m a - genesisTimeMs m a)
              (slotDurationMs m a)
            have hmod_lt := Nat.mod_lt (a.current_time_ms + disparity m a - genesisTimeMs m a) hd_pos
            have h1 : slotDurationMs m a * ((a.current_time_ms + disparity m a - genesisTimeMs m a) /
                slotDurationMs m a + 1) ≤ slotDurationMs m a * a.slot :=
              Nat.mul_le_mul_left _ hlt_slot
            rw [Nat.mul_succ] at h1
            rw [Nat.mul_comm a.slot]
            omega
          unfold isPastNat
          simp [show ¬(genesisTimeMs m a + a.slot * slotDurationMs m a + disparity m a < a.current_time_ms) by omega]

/-- Whenever `EthLib.Consensus.Store.isPastSlot` succeeds with `b`, `b = isPastNat m a`. -/
theorem ref_eq_isPastNat_when_ok {m : Memory} {a : Args}
    (hslot : a.slot < 2 ^ 64) (hcur : a.current_time_ms < 2 ^ 64)
    {b : Bool} (hok : ref m a = .ok b) :
    b = isPastNat m a := by
  have hg : (UInt64.ofNat (genesisTimeMs m a)).toNat = genesisTimeMs m a :=
    uint64_ofNat_toNat_eq _ (genesisTimeMs_lt m a)
  have hd : (UInt64.ofNat (slotDurationMs m a)).toNat = slotDurationMs m a :=
    uint64_ofNat_toNat_eq _ (slotDurationMs_lt m a)
  have hdisp : (UInt64.ofNat (disparity m a)).toNat = disparity m a :=
    uint64_ofNat_toNat_eq _ (disparity_lt m a)
  have hs : (UInt64.ofNat a.slot).toNat = a.slot := uint64_ofNat_toNat_eq _ hslot
  have hc : (UInt64.ofNat a.current_time_ms).toNat = a.current_time_ms :=
    uint64_ofNat_toNat_eq _ hcur
  unfold ref EthLib.Consensus.Store.isPastSlot at hok
  cases hfut : EthLib.Consensus.Store.isFutureSlot (configAt m a) (storeAt m a)
      (UInt64.ofNat a.slot) (UInt64.ofNat a.current_time_ms) with
  | error e =>
    simp [hfut, bind, Except.bind] at hok
  | ok fut =>
    cases fut with
    | true =>
      simp only [hfut, bind, Except.bind, pure, Except.pure, ↓reduceIte, Except.ok.injEq] at hok
      subst hok
      exact (isFutureSlot_ok_true_imp_not_past hslot hcur hfut).symm
    | false =>
      simp only [hfut, bind, Except.bind, pure, Except.pure, Bool.false_eq_true, ↓reduceIte] at hok
      unfold EthLib.Consensus.computeTimeAtSlotMs at hok
      rw [configAt_slotDurationMs, configAt_disparity, storeAt_genesisTimeMs] at hok
      cases hmul : EthLib.Base.Uint64.mulChecked (UInt64.ofNat a.slot)
          (UInt64.ofNat (slotDurationMs m a)) with
      | error e => simp [hmul, bind, Except.bind, Except.mapError] at hok
      | ok prod =>
        obtain ⟨hmul_lt, rfl⟩ := mulChecked_ok_iff.mp hmul
        simp only [hmul, bind, Except.bind] at hok
        cases hadd1 : EthLib.Base.Uint64.addChecked (UInt64.ofNat (genesisTimeMs m a))
            (UInt64.ofNat a.slot * UInt64.ofNat (slotDurationMs m a)) with
        | error e => simp [hadd1, Except.mapError] at hok
        | ok start =>
          obtain ⟨hadd1_lt, rfl⟩ := addChecked_ok_iff.mp hadd1
          simp only [hadd1, Except.mapError] at hok
          cases hadd2 : EthLib.Base.Uint64.addChecked
              (UInt64.ofNat (genesisTimeMs m a) +
                UInt64.ofNat a.slot * UInt64.ofNat (slotDurationMs m a))
              (UInt64.ofNat (disparity m a)) with
          | error e => simp [hadd2] at hok
          | ok latest =>
            obtain ⟨hadd2_lt, rfl⟩ := addChecked_ok_iff.mp hadd2
            simp only [hadd2, Except.ok.injEq] at hok
            have hmul_nat : (UInt64.ofNat a.slot * UInt64.ofNat (slotDurationMs m a)).toNat =
                a.slot * slotDurationMs m a := by
              rw [UInt64.toNat_mul, hs, hd, Nat.mod_eq_of_lt (by rw [hs, hd] at hmul_lt; exact hmul_lt)]
            have hstart_nat : (UInt64.ofNat (genesisTimeMs m a) +
                UInt64.ofNat a.slot * UInt64.ofNat (slotDurationMs m a)).toNat =
                genesisTimeMs m a + a.slot * slotDurationMs m a := by
              rw [UInt64.toNat_add, hg, hmul_nat,
                Nat.mod_eq_of_lt (by rw [hg, hmul_nat] at hadd1_lt; exact hadd1_lt)]
            have hlatest_nat : ((UInt64.ofNat (genesisTimeMs m a) +
                UInt64.ofNat a.slot * UInt64.ofNat (slotDurationMs m a)) +
                UInt64.ofNat (disparity m a)).toNat =
                genesisTimeMs m a + a.slot * slotDurationMs m a + disparity m a := by
              rw [UInt64.toNat_add, hstart_nat, hdisp,
                Nat.mod_eq_of_lt (by rw [hstart_nat, hdisp] at hadd2_lt; exact hadd2_lt)]
            rw [← hok]
            unfold isPastNat
            apply Bool.eq_iff_iff.mpr
            simp only [decide_eq_true_eq]
            change ((_ : UInt64).toNat < (UInt64.ofNat a.current_time_ms).toNat) ↔ _
            rw [hlatest_nat, hc]

/-- When neither `current_time_ms + disparity` nor `genesis_time_ms + slot * SLOT_DURATION_MS + disparity`
overflows `2^64` and `SLOT_DURATION_MS ≠ 0`, `EthLib.Consensus.Store.isPastSlot` returns `.ok (isPastNat m a)`. -/
theorem ref_eq_ok {m : Memory} {a : Args}
    (hslot : a.slot < 2 ^ 64) (hcur : a.current_time_ms < 2 ^ 64)
    (hdur : 0 < slotDurationMs m a)
    (hclock : a.current_time_ms + disparity m a < 2 ^ 64)
    (hstart : genesisTimeMs m a + a.slot * slotDurationMs m a + disparity m a < 2 ^ 64) :
    ref m a = .ok (isPastNat m a) := by
  have hg : (UInt64.ofNat (genesisTimeMs m a)).toNat = genesisTimeMs m a :=
    uint64_ofNat_toNat_eq _ (genesisTimeMs_lt m a)
  have hd : (UInt64.ofNat (slotDurationMs m a)).toNat = slotDurationMs m a :=
    uint64_ofNat_toNat_eq _ (slotDurationMs_lt m a)
  have hdisp : (UInt64.ofNat (disparity m a)).toNat = disparity m a :=
    uint64_ofNat_toNat_eq _ (disparity_lt m a)
  have hs : (UInt64.ofNat a.slot).toNat = a.slot := uint64_ofNat_toNat_eq _ hslot
  have hc : (UInt64.ofNat a.current_time_ms).toNat = a.current_time_ms :=
    uint64_ofNat_toNat_eq _ hcur
  have hfut_ok : ∃ b, EthLib.Consensus.Store.isFutureSlot (configAt m a) (storeAt m a)
      (UInt64.ofNat a.slot) (UInt64.ofNat a.current_time_ms) = .ok b := by
    unfold EthLib.Consensus.Store.isFutureSlot EthLib.Consensus.isFutureSlotAt
    rw [configAt_disparity, storeAt_genesisTimeMs]
    have hadd : EthLib.Base.Uint64.addChecked (UInt64.ofNat a.current_time_ms)
        (UInt64.ofNat (disparity m a)) =
        .ok (UInt64.ofNat a.current_time_ms + UInt64.ofNat (disparity m a)) :=
      addChecked_ok_iff.mpr ⟨by rw [hc, hdisp]; exact hclock, rfl⟩
    simp only [hadd, bind, Except.bind, pure, Except.pure, Except.mapError]
    by_cases hgen : UInt64.ofNat a.current_time_ms + UInt64.ofNat (disparity m a) <
        UInt64.ofNat (genesisTimeMs m a)
    · exact ⟨true, by simp [hgen]⟩
    · have hle_u : UInt64.ofNat (genesisTimeMs m a) ≤
          UInt64.ofNat a.current_time_ms + UInt64.ofNat (disparity m a) := by
        change ¬((UInt64.ofNat a.current_time_ms + UInt64.ofNat (disparity m a)).toNat <
          (UInt64.ofNat (genesisTimeMs m a)).toNat) at hgen
        change (UInt64.ofNat (genesisTimeMs m a)).toNat ≤
          (UInt64.ofNat a.current_time_ms + UInt64.ofNat (disparity m a)).toNat
        omega
      have hd_ne : UInt64.ofNat (slotDurationMs m a) ≠ 0 := by
        intro h0
        have := congrArg UInt64.toNat h0
        rw [hd, UInt64.toNat_zero] at this
        omega
      have hsub : EthLib.Base.Uint64.subChecked
          (UInt64.ofNat a.current_time_ms + UInt64.ofNat (disparity m a))
          (UInt64.ofNat (genesisTimeMs m a)) =
          .ok (UInt64.ofNat a.current_time_ms + UInt64.ofNat (disparity m a) -
            UInt64.ofNat (genesisTimeMs m a)) :=
        subChecked_ok_iff.mpr ⟨hle_u, rfl⟩
      have hdiv : EthLib.Base.Uint64.divChecked
          (UInt64.ofNat a.current_time_ms + UInt64.ofNat (disparity m a) -
            UInt64.ofNat (genesisTimeMs m a))
          (UInt64.ofNat (slotDurationMs m a)) =
          .ok ((UInt64.ofNat a.current_time_ms + UInt64.ofNat (disparity m a) -
            UInt64.ofNat (genesisTimeMs m a)) / UInt64.ofNat (slotDurationMs m a)) :=
        divChecked_ok_iff.mpr ⟨hd_ne, rfl⟩
      simp only [hgen, ↓reduceIte, EthLib.Consensus.computeSlotAtTimeMs]
      rw [configAt_slotDurationMs, hsub]
      simp only [bind, Except.bind, hdiv]
      exact ⟨_, rfl⟩
  obtain ⟨fut, hfut⟩ := hfut_ok
  have href_ok : ∃ b, ref m a = .ok b := by
    cases fut with
    | true =>
      exact ⟨false, by unfold ref EthLib.Consensus.Store.isPastSlot; simp [hfut, bind, Except.bind, pure, Except.pure]⟩
    | false =>
      have hmul_lt : a.slot * slotDurationMs m a < 2 ^ 64 := by omega
      have hadd1_lt : genesisTimeMs m a + a.slot * slotDurationMs m a < 2 ^ 64 := by omega
      have hmul_nat : (UInt64.ofNat a.slot * UInt64.ofNat (slotDurationMs m a)).toNat =
          a.slot * slotDurationMs m a := by
        rw [UInt64.toNat_mul, hs, hd, Nat.mod_eq_of_lt hmul_lt]
      have hstart_nat : (UInt64.ofNat (genesisTimeMs m a) +
          UInt64.ofNat a.slot * UInt64.ofNat (slotDurationMs m a)).toNat =
          genesisTimeMs m a + a.slot * slotDurationMs m a := by
        rw [UInt64.toNat_add, hg, hmul_nat, Nat.mod_eq_of_lt hadd1_lt]
      have hmul_ok : EthLib.Base.Uint64.mulChecked (UInt64.ofNat a.slot)
          (UInt64.ofNat (slotDurationMs m a)) =
          .ok (UInt64.ofNat a.slot * UInt64.ofNat (slotDurationMs m a)) :=
        mulChecked_ok_iff.mpr ⟨by rw [hs, hd]; exact hmul_lt, rfl⟩
      have hadd1_ok : EthLib.Base.Uint64.addChecked (UInt64.ofNat (genesisTimeMs m a))
          (UInt64.ofNat a.slot * UInt64.ofNat (slotDurationMs m a)) =
          .ok (UInt64.ofNat (genesisTimeMs m a) +
            UInt64.ofNat a.slot * UInt64.ofNat (slotDurationMs m a)) :=
        addChecked_ok_iff.mpr ⟨by rw [hg, hmul_nat]; exact hadd1_lt, rfl⟩
      have hadd2_ok : EthLib.Base.Uint64.addChecked
          (UInt64.ofNat (genesisTimeMs m a) +
            UInt64.ofNat a.slot * UInt64.ofNat (slotDurationMs m a))
          (UInt64.ofNat (disparity m a)) =
          .ok ((UInt64.ofNat (genesisTimeMs m a) +
            UInt64.ofNat a.slot * UInt64.ofNat (slotDurationMs m a)) +
            UInt64.ofNat (disparity m a)) :=
        addChecked_ok_iff.mpr ⟨by rw [hstart_nat, hdisp]; exact hstart, rfl⟩
      unfold ref EthLib.Consensus.Store.isPastSlot
      rw [hfut]
      simp only [bind, Except.bind, pure, Except.pure, Bool.false_eq_true, ↓reduceIte,
        EthLib.Consensus.computeTimeAtSlotMs]
      rw [configAt_slotDurationMs, configAt_disparity, storeAt_genesisTimeMs, hmul_ok]
      simp only [Except.mapError, hadd1_ok, hadd2_ok]
      exact ⟨_, rfl⟩
  obtain ⟨b, hb⟩ := href_ok
  rw [hb, ref_eq_isPastNat_when_ok hslot hcur hb]

theorem isPastNat_false_of_overflow {m : Memory} {a : Args}
    (hcur : a.current_time_ms < 2 ^ 64)
    (hov : 2 ^ 64 ≤ genesisTimeMs m a + a.slot * slotDurationMs m a + disparity m a) :
    isPastNat m a = false := by
  unfold isPastNat
  simp [show ¬(genesisTimeMs m a + a.slot * slotDurationMs m a + disparity m a < a.current_time_ms) by omega]

/-- Return value (`0` or `1`) matching `EthLib.Consensus.Store.isPastSlot` whenever it succeeds,
and returning `0` when `genesis_time_ms + slot * SLOT_DURATION_MS + disparity` does not fit in `u64`
(`docs/reference/networking.md`). -/
def expectedFlag (m : Memory) (a : Args) : Nat :=
  match ref m a with
  | .ok b => if b then 1 else 0
  | .error _ => if isPastNat m a then 1 else 0

theorem expectedFlag_eq (m : Memory) (a : Args)
    (hslot : a.slot < 2 ^ 64) (hcur : a.current_time_ms < 2 ^ 64) :
    expectedFlag m a = if isPastNat m a then 1 else 0 := by
  unfold expectedFlag
  cases h : ref m a with
  | ok b => rw [ref_eq_isPastNat_when_ok hslot hcur h]
  | error _ => rfl

/-- Caller must:
- `store` points to an 8-byte aligned, non-wrapping `STORE_FIXED`-byte (`2224`-byte) `Store` buffer.
- `slot` and `current_time_ms` are 64-bit unsigned integers passed in ABI registers. -/
def entry (_ : Memory) (a : Args) : Prop :=
  a.store % 8 = 0 ∧ Fits a.store STORE_FIXED ∧
  a.slot < 2 ^ 64 ∧ a.current_time_ms < 2 ^ 64

/-- Declared readable footprint: the `STORE_FIXED`-byte `Store` buffer. -/
def readable (_ : Memory) (a : Args) (p : Address) : Prop :=
  Within a.store STORE_FIXED p

/-- Reference behaviour: leaves all memory unchanged and returns `1` when
`current_time_ms` is strictly after `genesis_time_ms + slot * SLOT_DURATION_MS +
MAXIMUM_GOSSIP_CLOCK_DISPARITY`, else `0`, in the ABI integer return register. -/
def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  (∀ p, m' p = m p) ∧ status = expectedFlag m a

/-- Documented stack bound per ISA (`docs/reference/networking.md`). -/
def stackBytes : Isa → Nat
  | .x86_64 => 8
  | .arm64 => 0
  | .riscv64 => 0

/-- ISA-independent contract for `lantern_is_past_slot` (`docs/reference/networking.md`, Role L1).
`lantern_is_past_slot(store, slot, current_time_ms) -> flag` returns `0`/`1` in the integer
return register rather than a `LANTERN_OK`/`LANTERN_BUFFER_TOO_SMALL` status code;
`sufficient := False` reflects that no `BUFFER_TOO_SMALL` status contract applies
(`ARCHITECTURE.md` section 8). -/
def spec : Spec Args where
  name := "lantern_is_past_slot"
  entry := entry
  readable := readable
  writable := fun _ _ _ => False
  state := fun _ _ _ => False
  resourceFootprint := fun _ _ _ => False
  result := result
  sufficient := fun _ _ => False
  secret := fun _ _ _ => False
  callees := []
  effects := fun _ _ _ effs => effs = []
  stackBound isa _ _ := stackBytes isa

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro _ _ _ _ _ hs _
  cases hs

end Lantern.Reference.IsPastSlot
