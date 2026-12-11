import EthLib.Consensus.Gossip.Seen
import LanternReference.Common

/-!
EthLib-backed reference and ISA-independent `Lantern.Contract.Spec` for
`lantern_is_within_slot_range` (`docs/reference/networking.md`, `Role: L1`).

Returns `1` when `current_time_ms` lies in the inclusive slot range
`[slot, slot + slot_range]` with `MAXIMUM_GOSSIP_CLOCK_DISPARITY` allowance on both
ends, else `0`, using `EthLib.Consensus.Store.isWithinSlotRange`.
-/
namespace Lantern.Reference.IsWithinSlotRange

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

/-- ABI arguments for `lantern_is_within_slot_range(store, slot, slot_range, current_time_ms)`. -/
structure Args where
  store : Nat
  slot : Nat
  slot_range : Nat
  current_time_ms : Nat
  deriving DecidableEq, Repr

/-- Core ABI argument values in register order
(`store`, `slot`, `slot_range`, `current_time_ms`). -/
def argsList (a : Args) : List Nat :=
  [a.store, a.slot, a.slot_range, a.current_time_ms]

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
def disparity (m : Memory) (a : Args) : Nat :=
  u64At m (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY)

theorem genesisTimeMs_lt (m : Memory) (a : Args) : genesisTimeMs m a < 2 ^ 64 :=
  u64At_lt m _

theorem slotDurationMs_lt (m : Memory) (a : Args) : slotDurationMs m a < 2 ^ 64 :=
  u64At_lt m _

theorem disparity_lt (m : Memory) (a : Args) : disparity m a < 2 ^ 64 :=
  u64At_lt m _

/-- Construct an `EthLib.Consensus.Config` carrying `SLOT_DURATION_MS` and
`MAXIMUM_GOSSIP_CLOCK_DISPARITY`. -/
def configAt (m : Memory) (a : Args) : EthLib.Consensus.Config :=
  { EthLib.Consensus.Config.mainnet with
    SLOT_DURATION_MS := UInt64.ofNat (slotDurationMs m a)
    MAXIMUM_GOSSIP_CLOCK_DISPARITY := UInt64.ofNat (disparity m a) }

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

private theorem configAt_slotDurationMs (m : Memory) (a : Args) :
    (configAt m a).SLOT_DURATION_MS = UInt64.ofNat (slotDurationMs m a) := by
  unfold configAt; rfl

private theorem configAt_disparity (m : Memory) (a : Args) :
    (configAt m a).MAXIMUM_GOSSIP_CLOCK_DISPARITY = UInt64.ofNat (disparity m a) := by
  unfold configAt; rfl

private theorem storeAt_genesisTimeMs (m : Memory) (a : Args) :
    (storeAt m a).genesisTimeMs = UInt64.ofNat (genesisTimeMs m a) := by
  unfold storeAt; rfl

/-- EthLib reference result for `lantern_is_within_slot_range`. -/
def ref (m : Memory) (a : Args) : Except EthLib.Consensus.ForkChoiceError Bool :=
  EthLib.Consensus.Store.isWithinSlotRange (configAt m a) (storeAt m a)
    (UInt64.ofNat a.slot) (UInt64.ofNat a.slot_range) (UInt64.ofNat a.current_time_ms)

/-- Natural-number semantics of `lantern_is_within_slot_range`:
`slot * SLOT_DURATION_MS + genesis_time_ms ≤ current_time_ms + disparity` and
`current_time_ms ≤ (slot + slot_range + 1) * SLOT_DURATION_MS + genesis_time_ms + disparity`. -/
def isWithinSlotRangeNat (m : Memory) (a : Args) : Bool :=
  decide (a.slot * slotDurationMs m a + genesisTimeMs m a ≤ a.current_time_ms + disparity m a ∧
    a.current_time_ms ≤ (a.slot + a.slot_range + 1) * slotDurationMs m a + genesisTimeMs m a + disparity m a)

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

private theorem isFutureSlot_ok_iff_nat
    {m : Memory} {a : Args} (hslot : a.slot < 2 ^ 64) (hcur : a.current_time_ms < 2 ^ 64)
    {fut : Bool}
    (hfut : EthLib.Consensus.Store.isFutureSlot (configAt m a) (storeAt m a)
      (UInt64.ofNat a.slot) (UInt64.ofNat a.current_time_ms) = .ok fut) :
    fut = decide (a.current_time_ms + disparity m a < a.slot * slotDurationMs m a + genesisTimeMs m a) := by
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
  | error e => simp [hadd, bind, Except.bind, Except.mapError] at hfut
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
      simp only [hgen, ↓reduceIte, Except.ok.injEq] at hfut
      subst hfut
      symm
      rw [decide_eq_true_iff]
      omega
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
          simp only [hdiv, Except.ok.injEq] at hfut
          subst hfut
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
          have hdiv_lt_iff : ((UInt64.ofNat a.current_time_ms + UInt64.ofNat (disparity m a) -
              UInt64.ofNat (genesisTimeMs m a)) /
              UInt64.ofNat (slotDurationMs m a) < UInt64.ofNat a.slot) ↔
              a.current_time_ms + disparity m a < a.slot * slotDurationMs m a + genesisTimeMs m a := by
            change ((_ : UInt64).toNat < (UInt64.ofNat a.slot).toNat) ↔ _
            rw [UInt64.toNat_div, hsub_nat, hd, hs]
            constructor
            · intro hlt
              have hdiv_mod := Nat.div_add_mod (a.current_time_ms + disparity m a - genesisTimeMs m a)
                (slotDurationMs m a)
              have hmod_lt := Nat.mod_lt (a.current_time_ms + disparity m a - genesisTimeMs m a) hd_pos
              have h1 : slotDurationMs m a *
                  ((a.current_time_ms + disparity m a - genesisTimeMs m a) / slotDurationMs m a + 1) ≤
                  slotDurationMs m a * a.slot :=
                Nat.mul_le_mul_left _ hlt
              rw [Nat.mul_succ] at h1
              rw [Nat.mul_comm a.slot]
              omega
            · intro hlt
              rw [Nat.div_lt_iff_lt_mul hd_pos]
              omega
          exact Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using hdiv_lt_iff)

/-- Whenever `EthLib.Consensus.Store.isWithinSlotRange` succeeds with `b`,
`b = isWithinSlotRangeNat m a`. -/
theorem ref_eq_when_ok {m : Memory} {a : Args}
    (hslot : a.slot < 2 ^ 64) (hrange : a.slot_range < 2 ^ 64) (hcur : a.current_time_ms < 2 ^ 64)
    {b : Bool} (hok : ref m a = .ok b) :
    b = isWithinSlotRangeNat m a := by
  have hg : (UInt64.ofNat (genesisTimeMs m a)).toNat = genesisTimeMs m a :=
    uint64_ofNat_toNat_eq _ (genesisTimeMs_lt m a)
  have hd : (UInt64.ofNat (slotDurationMs m a)).toNat = slotDurationMs m a :=
    uint64_ofNat_toNat_eq _ (slotDurationMs_lt m a)
  have hdisp : (UInt64.ofNat (disparity m a)).toNat = disparity m a :=
    uint64_ofNat_toNat_eq _ (disparity_lt m a)
  have hs : (UInt64.ofNat a.slot).toNat = a.slot := uint64_ofNat_toNat_eq _ hslot
  have hr : (UInt64.ofNat a.slot_range).toNat = a.slot_range := uint64_ofNat_toNat_eq _ hrange
  have hc : (UInt64.ofNat a.current_time_ms).toNat = a.current_time_ms :=
    uint64_ofNat_toNat_eq _ hcur
  unfold ref EthLib.Consensus.Store.isWithinSlotRange at hok
  cases hfut : EthLib.Consensus.Store.isFutureSlot (configAt m a) (storeAt m a)
      (UInt64.ofNat a.slot) (UInt64.ofNat a.current_time_ms) with
  | error e => simp [hfut, bind, Except.bind] at hok
  | ok fut =>
    have hfut_nat := isFutureSlot_ok_iff_nat hslot hcur hfut
    cases fut with
    | true =>
      simp only [hfut, bind, Except.bind, pure, Except.pure, ↓reduceIte, Except.ok.injEq] at hok
      subst hok
      have hlt : a.current_time_ms + disparity m a < a.slot * slotDurationMs m a + genesisTimeMs m a := by
        have h1 : decide (a.current_time_ms + disparity m a <
            a.slot * slotDurationMs m a + genesisTimeMs m a) = true := hfut_nat.symm
        simpa only [decide_eq_true_eq] using h1
      unfold isWithinSlotRangeNat
      symm
      rw [decide_eq_false_iff_not]
      omega
    | false =>
      have hle_start : a.slot * slotDurationMs m a + genesisTimeMs m a ≤
          a.current_time_ms + disparity m a := by
        have h1 : decide (a.current_time_ms + disparity m a <
            a.slot * slotDurationMs m a + genesisTimeMs m a) = false := hfut_nat.symm
        have h2 : ¬(a.current_time_ms + disparity m a <
            a.slot * slotDurationMs m a + genesisTimeMs m a) :=
          decide_eq_false_iff_not.mp h1
        omega
      simp only [hfut, bind, Except.bind, pure, Except.pure, Bool.false_eq_true, ↓reduceIte] at hok
      cases haddS : EthLib.Base.Uint64.addChecked (UInt64.ofNat a.slot)
          (UInt64.ofNat a.slot_range) with
      | error e => simp [haddS, Except.mapError] at hok
      | ok sr =>
        obtain ⟨hsr_lt, rfl⟩ := addChecked_ok_iff.mp haddS
        simp only [haddS] at hok
        cases hadd1 : EthLib.Base.Uint64.addChecked
            (UInt64.ofNat a.slot + UInt64.ofNat a.slot_range) 1 with
        | error e => simp [hadd1, Except.mapError] at hok
        | ok after =>
          obtain ⟨hafter_lt, rfl⟩ := addChecked_ok_iff.mp hadd1
          simp only [hadd1, Except.mapError] at hok
          unfold EthLib.Consensus.computeTimeAtSlotMs at hok
          rw [configAt_slotDurationMs, configAt_disparity, storeAt_genesisTimeMs] at hok
          cases hmul : EthLib.Base.Uint64.mulChecked
              ((UInt64.ofNat a.slot + UInt64.ofNat a.slot_range) + 1)
              (UInt64.ofNat (slotDurationMs m a)) with
          | error e => simp [hmul, bind, Except.bind] at hok
          | ok prod =>
            obtain ⟨hmul_lt, rfl⟩ := mulChecked_ok_iff.mp hmul
            simp only [hmul, bind, Except.bind] at hok
            cases haddG : EthLib.Base.Uint64.addChecked (UInt64.ofNat (genesisTimeMs m a))
                (((UInt64.ofNat a.slot + UInt64.ofNat a.slot_range) + 1) *
                  UInt64.ofNat (slotDurationMs m a)) with
            | error e => simp [haddG] at hok
            | ok stop =>
              obtain ⟨hstop_lt, rfl⟩ := addChecked_ok_iff.mp haddG
              simp only [haddG] at hok
              cases haddD : EthLib.Base.Uint64.addChecked
                  (UInt64.ofNat (genesisTimeMs m a) +
                    ((UInt64.ofNat a.slot + UInt64.ofNat a.slot_range) + 1) *
                      UInt64.ofNat (slotDurationMs m a))
                  (UInt64.ofNat (disparity m a)) with
              | error e => simp [haddD] at hok
              | ok earliest =>
                obtain ⟨hear_lt, rfl⟩ := addChecked_ok_iff.mp haddD
                simp only [haddD, Except.ok.injEq] at hok
                subst hok
                have hsr_nat : (UInt64.ofNat a.slot + UInt64.ofNat a.slot_range).toNat =
                    a.slot + a.slot_range := by
                  rw [UInt64.toNat_add, hs, hr, Nat.mod_eq_of_lt (by rw [hs, hr] at hsr_lt; exact hsr_lt)]
                have hafter_nat : ((UInt64.ofNat a.slot + UInt64.ofNat a.slot_range) + 1).toNat =
                    a.slot + a.slot_range + 1 := by
                  rw [UInt64.toNat_add, hsr_nat, show (1 : UInt64).toNat = 1 from rfl,
                    Nat.mod_eq_of_lt (by rw [hsr_nat, show (1 : UInt64).toNat = 1 from rfl] at hafter_lt; exact hafter_lt)]
                have hmul_nat : (((UInt64.ofNat a.slot + UInt64.ofNat a.slot_range) + 1) *
                    UInt64.ofNat (slotDurationMs m a)).toNat =
                    (a.slot + a.slot_range + 1) * slotDurationMs m a := by
                  rw [UInt64.toNat_mul, hafter_nat, hd,
                    Nat.mod_eq_of_lt (by rw [hafter_nat, hd] at hmul_lt; exact hmul_lt)]
                have hstop_nat : (UInt64.ofNat (genesisTimeMs m a) +
                    ((UInt64.ofNat a.slot + UInt64.ofNat a.slot_range) + 1) *
                      UInt64.ofNat (slotDurationMs m a)).toNat =
                    genesisTimeMs m a + (a.slot + a.slot_range + 1) * slotDurationMs m a := by
                  rw [UInt64.toNat_add, hg, hmul_nat,
                    Nat.mod_eq_of_lt (by rw [hg, hmul_nat] at hstop_lt; exact hstop_lt)]
                have hear_nat : ((UInt64.ofNat (genesisTimeMs m a) +
                    ((UInt64.ofNat a.slot + UInt64.ofNat a.slot_range) + 1) *
                      UInt64.ofNat (slotDurationMs m a)) +
                    UInt64.ofNat (disparity m a)).toNat =
                    genesisTimeMs m a + (a.slot + a.slot_range + 1) * slotDurationMs m a +
                      disparity m a := by
                  rw [UInt64.toNat_add, hstop_nat, hdisp,
                    Nat.mod_eq_of_lt (by rw [hstop_nat, hdisp] at hear_lt; exact hear_lt)]
                have hlt_iff : ((UInt64.ofNat (genesisTimeMs m a) +
                    ((UInt64.ofNat a.slot + UInt64.ofNat a.slot_range) + 1) *
                      UInt64.ofNat (slotDurationMs m a)) +
                    UInt64.ofNat (disparity m a) < UInt64.ofNat a.current_time_ms) ↔
                    (a.slot + a.slot_range + 1) * slotDurationMs m a + genesisTimeMs m a +
                      disparity m a < a.current_time_ms := by
                  change ((_ : UInt64).toNat < (UInt64.ofNat a.current_time_ms).toNat) ↔ _
                  rw [hear_nat, hc]
                  omega
                unfold isWithinSlotRangeNat
                apply Bool.eq_iff_iff.mpr
                simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
                rw [hlt_iff]
                omega

/-- When neither `current_time_ms + disparity`, `slot + slot_range + 1`, nor
`genesis_time_ms + (slot + slot_range + 1) * SLOT_DURATION_MS + disparity` overflows `2^64`
and `SLOT_DURATION_MS ≠ 0`, `EthLib.Consensus.Store.isWithinSlotRange` returns
`.ok (isWithinSlotRangeNat m a)`. -/
theorem ref_eq_ok {m : Memory} {a : Args}
    (hslot : a.slot < 2 ^ 64) (hrange : a.slot_range < 2 ^ 64) (hcur : a.current_time_ms < 2 ^ 64)
    (hdur : 0 < slotDurationMs m a)
    (hclock : a.current_time_ms + disparity m a < 2 ^ 64)
    (hafter : a.slot + a.slot_range + 1 < 2 ^ 64)
    (hend : genesisTimeMs m a + (a.slot + a.slot_range + 1) * slotDurationMs m a +
      disparity m a < 2 ^ 64) :
    ref m a = .ok (isWithinSlotRangeNat m a) := by
  have hg : (UInt64.ofNat (genesisTimeMs m a)).toNat = genesisTimeMs m a :=
    uint64_ofNat_toNat_eq _ (genesisTimeMs_lt m a)
  have hd : (UInt64.ofNat (slotDurationMs m a)).toNat = slotDurationMs m a :=
    uint64_ofNat_toNat_eq _ (slotDurationMs_lt m a)
  have hdisp : (UInt64.ofNat (disparity m a)).toNat = disparity m a :=
    uint64_ofNat_toNat_eq _ (disparity_lt m a)
  have hs : (UInt64.ofNat a.slot).toNat = a.slot := uint64_ofNat_toNat_eq _ hslot
  have hr : (UInt64.ofNat a.slot_range).toNat = a.slot_range := uint64_ofNat_toNat_eq _ hrange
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
      exact ⟨false, by
        unfold ref EthLib.Consensus.Store.isWithinSlotRange
        simp [hfut, bind, Except.bind, pure, Except.pure]⟩
    | false =>
      have hsr_lt : a.slot + a.slot_range < 2 ^ 64 := by omega
      have hsr_nat : (UInt64.ofNat a.slot + UInt64.ofNat a.slot_range).toNat =
          a.slot + a.slot_range := by
        rw [UInt64.toNat_add, hs, hr, Nat.mod_eq_of_lt hsr_lt]
      have hafter_nat : ((UInt64.ofNat a.slot + UInt64.ofNat a.slot_range) + 1).toNat =
          a.slot + a.slot_range + 1 := by
        rw [UInt64.toNat_add, hsr_nat, show (1 : UInt64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt hafter]
      have hmul_lt : (a.slot + a.slot_range + 1) * slotDurationMs m a < 2 ^ 64 := by omega
      have hstop_lt : genesisTimeMs m a + (a.slot + a.slot_range + 1) * slotDurationMs m a < 2 ^ 64 := by
        omega
      have hmul_nat : (((UInt64.ofNat a.slot + UInt64.ofNat a.slot_range) + 1) *
          UInt64.ofNat (slotDurationMs m a)).toNat =
          (a.slot + a.slot_range + 1) * slotDurationMs m a := by
        rw [UInt64.toNat_mul, hafter_nat, hd, Nat.mod_eq_of_lt hmul_lt]
      have hstop_nat : (UInt64.ofNat (genesisTimeMs m a) +
          ((UInt64.ofNat a.slot + UInt64.ofNat a.slot_range) + 1) *
            UInt64.ofNat (slotDurationMs m a)).toNat =
          genesisTimeMs m a + (a.slot + a.slot_range + 1) * slotDurationMs m a := by
        rw [UInt64.toNat_add, hg, hmul_nat, Nat.mod_eq_of_lt hstop_lt]
      have haddS : EthLib.Base.Uint64.addChecked (UInt64.ofNat a.slot)
          (UInt64.ofNat a.slot_range) =
          .ok (UInt64.ofNat a.slot + UInt64.ofNat a.slot_range) :=
        addChecked_ok_iff.mpr ⟨by rw [hs, hr]; exact hsr_lt, rfl⟩
      have hadd1 : EthLib.Base.Uint64.addChecked
          (UInt64.ofNat a.slot + UInt64.ofNat a.slot_range) 1 =
          .ok ((UInt64.ofNat a.slot + UInt64.ofNat a.slot_range) + 1) :=
        addChecked_ok_iff.mpr ⟨by rw [hsr_nat, show (1 : UInt64).toNat = 1 from rfl]; exact hafter, rfl⟩
      have hmul : EthLib.Base.Uint64.mulChecked
          ((UInt64.ofNat a.slot + UInt64.ofNat a.slot_range) + 1)
          (UInt64.ofNat (slotDurationMs m a)) =
          .ok (((UInt64.ofNat a.slot + UInt64.ofNat a.slot_range) + 1) *
            UInt64.ofNat (slotDurationMs m a)) :=
        mulChecked_ok_iff.mpr ⟨by rw [hafter_nat, hd]; exact hmul_lt, rfl⟩
      have haddG : EthLib.Base.Uint64.addChecked (UInt64.ofNat (genesisTimeMs m a))
          (((UInt64.ofNat a.slot + UInt64.ofNat a.slot_range) + 1) *
            UInt64.ofNat (slotDurationMs m a)) =
          .ok (UInt64.ofNat (genesisTimeMs m a) +
            ((UInt64.ofNat a.slot + UInt64.ofNat a.slot_range) + 1) *
              UInt64.ofNat (slotDurationMs m a)) :=
        addChecked_ok_iff.mpr ⟨by rw [hg, hmul_nat]; exact hstop_lt, rfl⟩
      have haddD : EthLib.Base.Uint64.addChecked
          (UInt64.ofNat (genesisTimeMs m a) +
            ((UInt64.ofNat a.slot + UInt64.ofNat a.slot_range) + 1) *
              UInt64.ofNat (slotDurationMs m a))
          (UInt64.ofNat (disparity m a)) =
          .ok ((UInt64.ofNat (genesisTimeMs m a) +
            ((UInt64.ofNat a.slot + UInt64.ofNat a.slot_range) + 1) *
              UInt64.ofNat (slotDurationMs m a)) +
            UInt64.ofNat (disparity m a)) :=
        addChecked_ok_iff.mpr ⟨by rw [hstop_nat, hdisp]; exact hend, rfl⟩
      unfold ref EthLib.Consensus.Store.isWithinSlotRange
      rw [hfut]
      simp only [bind, Except.bind, pure, Except.pure, Bool.false_eq_true, ↓reduceIte,
        haddS, hadd1, EthLib.Consensus.computeTimeAtSlotMs]
      simp only [Except.mapError]
      rw [configAt_slotDurationMs, configAt_disparity, storeAt_genesisTimeMs, hmul]
      simp only [haddG, haddD]
      exact ⟨_, rfl⟩
  obtain ⟨b, hb⟩ := href_ok
  rw [hb, ref_eq_when_ok hslot hrange hcur hb]

/-- Return value (`0` or `1`) matching `EthLib.Consensus.Store.isWithinSlotRange` whenever it
succeeds, and returning `if isWithinSlotRangeNat m a then 1 else 0` when the upper-bound
computation overflows `u64` (saturated to `UINT64_MAX` in the assembly). -/
def expectedFlag (m : Memory) (a : Args) : Nat :=
  match ref m a with
  | .ok b => if b then 1 else 0
  | .error _ => if isWithinSlotRangeNat m a then 1 else 0

theorem expectedFlag_eq (m : Memory) (a : Args)
    (hslot : a.slot < 2 ^ 64) (hrange : a.slot_range < 2 ^ 64) (hcur : a.current_time_ms < 2 ^ 64) :
    expectedFlag m a = if isWithinSlotRangeNat m a then 1 else 0 := by
  unfold expectedFlag
  cases h : ref m a with
  | ok b => rw [ref_eq_when_ok hslot hrange hcur h]
  | error _ => rfl

/-- Caller must:
- `store` points to an 8-byte aligned, non-wrapping `STORE_FIXED`-byte (`2224`-byte) `Store` buffer.
- `slot`, `slot_range`, and `current_time_ms` are 64-bit unsigned integers passed in ABI registers.
- `store.config.SLOT_DURATION_MS` is nonzero (`0 < slotDurationMs m a`).
- `current_time_ms + store.config.MAXIMUM_GOSSIP_CLOCK_DISPARITY < 2^64 - 1`. -/
def entry (m : Memory) (a : Args) : Prop :=
  a.store % 8 = 0 ∧ Fits a.store STORE_FIXED ∧
  a.slot < 2 ^ 64 ∧ a.slot_range < 2 ^ 64 ∧ a.current_time_ms < 2 ^ 64 ∧
  0 < slotDurationMs m a ∧ a.current_time_ms + disparity m a < 2 ^ 64 - 1

/-- Declared readable footprint: the `STORE_FIXED`-byte `Store` buffer. -/
def readable (_ : Memory) (a : Args) (p : Address) : Prop :=
  Within a.store STORE_FIXED p

/-- Reference behaviour: leaves all memory unchanged and returns `1` when `current_time_ms` is
within `[slot, slot + slot_range]` with `MAXIMUM_GOSSIP_CLOCK_DISPARITY` at both ends, else `0`. -/
def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  (∀ p, m' p = m p) ∧ status = expectedFlag m a

/-- Documented stack bound per ISA (`docs/reference/networking.md`). -/
def stackBytes : Isa → Nat
  | .x86_64 => 8
  | .arm64 => 0
  | .riscv64 => 0

/-- ISA-independent contract for `lantern_is_within_slot_range`
(`docs/reference/networking.md`, Role L1). -/
def spec : Spec Args where
  name := "lantern_is_within_slot_range"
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

end Lantern.Reference.IsWithinSlotRange
