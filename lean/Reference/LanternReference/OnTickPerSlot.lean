import EthLib.Consensus.ForkChoice.Handlers
import LanternReference.Common
import LanternReference.UpdateCheckpoints

/-!
EthLib-backed reference and ISA-independent `Lantern.Contract.Spec` for
`lantern_on_tick_per_slot` (`docs/reference/fork-choice.md`, `Role: L1`,
`ARCHITECTURE.md` sections 3, 6, 8).

Advances `store.time_ms` to `time_ms` (`EthLib.Consensus.Store.onTickPerSlot`).
When the initial `store.time_ms` is before `store.genesis_time_ms` (invalid store state),
leaves `store` unchanged without writing any field. Otherwise:
- updates `store.time_ms := time_ms`;
- when `previous_slot < current_slot`, zeroes the 32-byte `store.proposer_boost_root`;
- when `previous_slot < current_slot` and `current_slot % SLOTS_PER_EPOCH = 0`, updates
  `store.justified_checkpoint` and `store.finalized_checkpoint` from
  `store.unrealized_justified_checkpoint` and `store.unrealized_finalized_checkpoint`
  via `lantern_update_checkpoints`.
Void return ABI (`rax`/`x0`/`a0` not zeroed; status unconstrained in `Spec.result`,
`Spec.state := fun _ _ _ => False`).
-/
namespace Lantern.Reference.OnTickPerSlot

open Lantern.Reference
open Lantern.Contract
open Lantern.Models

/-- Field byte offsets and sizes (`include/lantern.inc`, `include/types.inc`). -/
def STORE_TIME_MS_OFFSET : Nat := 8
def STORE_GENESIS_TIME_MS_OFFSET : Nat := 16
def STORE_JUSTIFIED_CHECKPOINT_OFFSET : Nat := UpdateCheckpoints.STORE_JUSTIFIED_CHECKPOINT_OFFSET
def STORE_FINALIZED_CHECKPOINT_OFFSET : Nat := UpdateCheckpoints.STORE_FINALIZED_CHECKPOINT_OFFSET
def STORE_UNREALIZED_JUSTIFIED_CHECKPOINT_OFFSET : Nat := 104
def STORE_UNREALIZED_FINALIZED_CHECKPOINT_OFFSET : Nat := 144
def STORE_PROPOSER_BOOST_ROOT_OFFSET : Nat := 184
def PROPOSER_BOOST_ROOT_BYTES : Nat := 32
def CHECKPOINT_BYTES : Nat := UpdateCheckpoints.CHECKPOINT_BYTES
def STORE_CONFIG_OFFSET : Nat := UpdateCheckpoints.STORE_CONFIG_OFFSET
def CONFIG_SLOT_DURATION_MS_OFFSET : Nat := 120
def STORE_SLOT_DURATION_MS_OFFSET : Nat := STORE_CONFIG_OFFSET + CONFIG_SLOT_DURATION_MS_OFFSET
def CONFIG_SIZE : Nat := UpdateCheckpoints.CONFIG_SIZE
def STORE_FIXED : Nat := UpdateCheckpoints.STORE_FIXED

/-- ABI and preset arguments for `lantern_on_tick_per_slot(store, time_ms)`. -/
structure Args where
  preset : Preset
  store : Nat
  timeMs : Nat
  deriving DecidableEq, Repr

/-- Pointer and register arguments in core ABI order (`store`, `time_ms`). -/
def argsList (a : Args) : List Nat := [a.store, a.timeMs]

/-- Map `Lantern.Models.Preset` to `EthLib.Consensus.Preset`. -/
def toEthLibPreset : Preset → EthLib.Consensus.Preset
  | .mainnet => .mainnet
  | .minimal => .minimal

/-- `SLOTS_PER_EPOCH` per preset (`32` for `mainnet`, `8` for `minimal`). -/
def slotsPerEpoch : Preset → Nat
  | .mainnet => 32
  | .minimal => 8

theorem toEthLibPreset_slotsPerEpoch (p : Preset) :
    (toEthLibPreset p).SLOTS_PER_EPOCH = UInt64.ofNat (slotsPerEpoch p) := by
  cases p <;> decide

theorem slotsPerEpoch_pos (p : Preset) : 0 < slotsPerEpoch p := by
  cases p <;> decide

theorem slotsPerEpoch_lt (p : Preset) : slotsPerEpoch p < 2 ^ 64 := by
  cases p <;> decide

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

/-- `store.time_ms` read as a `u64` at `store + 8`. -/
def storeTimeMs (m : Memory) (a : Args) : Nat :=
  u64At m (a.store + STORE_TIME_MS_OFFSET)

/-- `store.genesis_time_ms` read as a `u64` at `store + 16`. -/
def genesisTimeMs (m : Memory) (a : Args) : Nat :=
  u64At m (a.store + STORE_GENESIS_TIME_MS_OFFSET)

/-- `store.config.SLOT_DURATION_MS` read as a `u64` at `store + 416` (`0x1a0`). -/
def slotDurationMs (m : Memory) (a : Args) : Nat :=
  u64At m (a.store + STORE_SLOT_DURATION_MS_OFFSET)

/-- Previous slot computed from `store.time_ms`, `store.genesis_time_ms`, and `SLOT_DURATION_MS`. -/
def prevSlot (m : Memory) (a : Args) : Nat :=
  (storeTimeMs m a - genesisTimeMs m a) / slotDurationMs m a

/-- Current slot computed from `a.timeMs`, `store.genesis_time_ms`, and `SLOT_DURATION_MS`. -/
def currSlot (m : Memory) (a : Args) : Nat :=
  (a.timeMs - genesisTimeMs m a) / slotDurationMs m a

theorem prevSlot_lt (m : Memory) (a : Args) : prevSlot m a < 2 ^ 64 := by
  have ht : storeTimeMs m a < 2 ^ 64 := u64At_lt m _
  have hd := Nat.div_le_self (storeTimeMs m a - genesisTimeMs m a) (slotDurationMs m a)
  unfold prevSlot; omega

theorem currSlot_lt (m : Memory) (a : Args) (ht : a.timeMs < 2 ^ 64) : currSlot m a < 2 ^ 64 := by
  have hd := Nat.div_le_self (a.timeMs - genesisTimeMs m a) (slotDurationMs m a)
  unfold currSlot; omega

/-- Construct an `EthLib.Consensus.Config` carrying `SLOT_DURATION_MS` from memory. -/
@[irreducible] def configAt (m : Memory) (a : Args) : EthLib.Consensus.Config :=
  { EthLib.Consensus.Config.mainnet with
    SLOT_DURATION_MS := UInt64.ofNat (slotDurationMs m a) }

private theorem configAt_slotDurationMs (m : Memory) (a : Args) :
    (configAt m a).SLOT_DURATION_MS = UInt64.ofNat (slotDurationMs m a) := by
  unfold configAt; rfl

/-- Read a 32-byte `Root` from memory `m` at `p`. -/
def rootAt (m : Memory) (p : Nat) : EthLib.Consensus.Root :=
  Vector.ofFn fun i : Fin 32 => byteAt m (p + i.val)

/-- Construct an `EthLib.Consensus.Store` carrying the time, checkpoint, and
`proposer_boost_root` fields read by `on_tick_per_slot`. -/
@[irreducible] def storeAt (p : Preset) (m : Memory) (storePtr : Nat) :
    EthLib.Consensus.Store (toEthLibPreset p) .phase0 where
  timeMs := UInt64.ofNat (u64At m (storePtr + STORE_TIME_MS_OFFSET))
  genesisTimeMs := UInt64.ofNat (u64At m (storePtr + STORE_GENESIS_TIME_MS_OFFSET))
  justifiedCheckpoint := UpdateCheckpoints.checkpointAt m (storePtr + STORE_JUSTIFIED_CHECKPOINT_OFFSET)
  finalizedCheckpoint := UpdateCheckpoints.checkpointAt m (storePtr + STORE_FINALIZED_CHECKPOINT_OFFSET)
  unrealizedJustifiedCheckpoint :=
    UpdateCheckpoints.checkpointAt m (storePtr + STORE_UNREALIZED_JUSTIFIED_CHECKPOINT_OFFSET)
  unrealizedFinalizedCheckpoint :=
    UpdateCheckpoints.checkpointAt m (storePtr + STORE_UNREALIZED_FINALIZED_CHECKPOINT_OFFSET)
  proposerBoostRoot := rootAt m (storePtr + STORE_PROPOSER_BOOST_ROOT_OFFSET)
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

private theorem storeAt_timeMs (p : Preset) (m : Memory) (a : Args) :
    (storeAt p m a.store).timeMs = UInt64.ofNat (storeTimeMs m a) := by
  unfold storeAt storeTimeMs; rfl

private theorem storeAt_genesisTimeMs (p : Preset) (m : Memory) (a : Args) :
    (storeAt p m a.store).genesisTimeMs = UInt64.ofNat (genesisTimeMs m a) := by
  unfold storeAt genesisTimeMs; rfl

private theorem storeAt_justified (p : Preset) (m : Memory) (a : Args) :
    (storeAt p m a.store).justifiedCheckpoint =
      UpdateCheckpoints.checkpointAt m (a.store + STORE_JUSTIFIED_CHECKPOINT_OFFSET) := by
  unfold storeAt; rfl

private theorem storeAt_finalized (p : Preset) (m : Memory) (a : Args) :
    (storeAt p m a.store).finalizedCheckpoint =
      UpdateCheckpoints.checkpointAt m (a.store + STORE_FINALIZED_CHECKPOINT_OFFSET) := by
  unfold storeAt; rfl

private theorem storeAt_unrealizedJustified (p : Preset) (m : Memory) (a : Args) :
    (storeAt p m a.store).unrealizedJustifiedCheckpoint =
      UpdateCheckpoints.checkpointAt m (a.store + STORE_UNREALIZED_JUSTIFIED_CHECKPOINT_OFFSET) := by
  unfold storeAt; rfl

private theorem storeAt_unrealizedFinalized (p : Preset) (m : Memory) (a : Args) :
    (storeAt p m a.store).unrealizedFinalizedCheckpoint =
      UpdateCheckpoints.checkpointAt m (a.store + STORE_UNREALIZED_FINALIZED_CHECKPOINT_OFFSET) := by
  unfold storeAt; rfl

private theorem storeAt_proposerBoostRoot (p : Preset) (m : Memory) (a : Args) :
    (storeAt p m a.store).proposerBoostRoot =
      rootAt m (a.store + STORE_PROPOSER_BOOST_ROOT_OFFSET) := by
  unfold storeAt; rfl

/-- EthLib-backed reference function for `lantern_on_tick_per_slot`. -/
def ref (m : Memory) (a : Args) :
    Except EthLib.Consensus.ForkChoiceError (EthLib.Consensus.Store (toEthLibPreset a.preset) .phase0) :=
  (storeAt a.preset m a.store).onTickPerSlot (configAt m a) (UInt64.ofNat a.timeMs)

/-- Memory at `p` holds a 32-byte `Root` `r`. -/
def HoldsRoot (m : Memory) (p : Nat) (r : EthLib.Consensus.Root) : Prop :=
  ∀ i : Fin 32, byteAt m (p + i.val) = r[i.val]

theorem holdsRoot_rootAt_iff (m m' : Memory) (dst src : Nat) :
    HoldsRoot m' dst (rootAt m src) ↔
      ∀ i < 32, m' (addr (dst + i)) = m (addr (src + i)) := by
  constructor
  · intro h i hi
    have hb := h ⟨i, hi⟩
    simp only [rootAt, Vector.getElem_ofFn] at hb
    exact congrArg UInt8.toBitVec hb
  · intro h i
    simp only [rootAt, Vector.getElem_ofFn]
    exact UInt8.eq_of_toBitVec_eq (h i.val i.isLt)

theorem holdsRoot_zero_iff (m' : Memory) (dst : Nat) :
    HoldsRoot m' dst (Vector.replicate 32 0) ↔
      ∀ i < 32, m' (addr (dst + i)) = 0#8 := by
  constructor
  · intro h i hi
    have hb := h ⟨i, hi⟩
    simp only [Vector.getElem_replicate] at hb
    exact congrArg UInt8.toBitVec hb
  · intro h i
    simp only [Vector.getElem_replicate]
    exact UInt8.eq_of_toBitVec_eq (h i.val i.isLt)

private theorem getCurrentSlot_ok {p : Preset} {t g d : Nat}
    (ht : t < 2 ^ 64) (hg : g < 2 ^ 64) (hd : d < 2 ^ 64)
    (hle : g ≤ t) (hnz : d ≠ 0)
    (s : EthLib.Consensus.Store (toEthLibPreset p) .phase0)
    (hs_t : s.timeMs = UInt64.ofNat t) (hs_g : s.genesisTimeMs = UInt64.ofNat g)
    (c : EthLib.Consensus.Config) (hc_d : c.SLOT_DURATION_MS = UInt64.ofNat d) :
    s.getCurrentSlot c = .ok (UInt64.ofNat ((t - g) / d)) := by
  have ht_u : (UInt64.ofNat t).toNat = t := UInt64.toNat_ofNat_of_lt' ht
  have hg_u : (UInt64.ofNat g).toNat = g := UInt64.toNat_ofNat_of_lt' hg
  have hd_u : (UInt64.ofNat d).toNat = d := UInt64.toNat_ofNat_of_lt' hd
  have hle_u : UInt64.ofNat g ≤ UInt64.ofNat t := by
    change (UInt64.ofNat g).toNat ≤ (UInt64.ofNat t).toNat; rw [hg_u, ht_u]; exact hle
  have hd_ne : UInt64.ofNat d ≠ 0 := by
    intro h0; apply hnz; have := congrArg UInt64.toNat h0; simpa [hd_u] using this
  have hdiv_nat : ((UInt64.ofNat t - UInt64.ofNat g) / UInt64.ofNat d).toNat = (t - g) / d := by
    rw [UInt64.toNat_div, UInt64.toNat_sub_of_le _ _ hle_u, ht_u, hg_u, hd_u]
  have hdiv_lt : (t - g) / d < 2 ^ 64 := by
    have := Nat.div_le_self (t - g) d; omega
  have hdiv_bv : (UInt64.ofNat t - UInt64.ofNat g) / UInt64.ofNat d = UInt64.ofNat ((t - g) / d) :=
    UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by
      change ((UInt64.ofNat t - UInt64.ofNat g) / UInt64.ofNat d).toNat = (UInt64.ofNat ((t - g) / d)).toNat
      rw [hdiv_nat, UInt64.toNat_ofNat_of_lt' hdiv_lt]))
  unfold EthLib.Consensus.Store.getCurrentSlot EthLib.Consensus.computeSlotAtTimeMs
  rw [hs_t, hs_g, hc_d]
  change Except.mapError EthLib.Consensus.ForkChoiceError.arith
    (EthLib.Base.Uint64.subChecked (UInt64.ofNat t) (UInt64.ofNat g) >>=
      fun diff => EthLib.Base.Uint64.divChecked diff (UInt64.ofNat d)) = _
  simp only [EthLib.Base.Uint64.subChecked, hle_u, ↓reduceIte, Bind.bind, Except.bind,
    EthLib.Base.Uint64.divChecked, hd_ne, Except.mapError, hdiv_bv]

private theorem getCurrentSlot_underflow {p : Preset} {t g : Nat}
    (ht : t < 2 ^ 64) (hg : g < 2 ^ 64) (hlt : t < g)
    (s : EthLib.Consensus.Store (toEthLibPreset p) .phase0)
    (hs_t : s.timeMs = UInt64.ofNat t) (hs_g : s.genesisTimeMs = UInt64.ofNat g)
    (c : EthLib.Consensus.Config) :
    s.getCurrentSlot c =
      .error (.arith (.underflow (UInt64.ofNat t) (UInt64.ofNat g))) := by
  have ht_u : (UInt64.ofNat t).toNat = t := UInt64.toNat_ofNat_of_lt' ht
  have hg_u : (UInt64.ofNat g).toNat = g := UInt64.toNat_ofNat_of_lt' hg
  have hnot : ¬(UInt64.ofNat g ≤ UInt64.ofNat t) := by
    change ¬((UInt64.ofNat g).toNat ≤ (UInt64.ofNat t).toNat); rw [hg_u, ht_u]; omega
  unfold EthLib.Consensus.Store.getCurrentSlot EthLib.Consensus.computeSlotAtTimeMs
  rw [hs_t, hs_g]
  change Except.mapError EthLib.Consensus.ForkChoiceError.arith
    (EthLib.Base.Uint64.subChecked (UInt64.ofNat t) (UInt64.ofNat g) >>=
      fun diff => EthLib.Base.Uint64.divChecked diff c.SLOT_DURATION_MS) = _
  simp [EthLib.Base.Uint64.subChecked, hnot, Bind.bind, Except.bind, Except.mapError]

private theorem computeSlotsSinceEpochStart_eq {p : Preset} {s : Nat} (hs : s < 2 ^ 64) :
    EthLib.Consensus.computeSlotsSinceEpochStart (toEthLibPreset p) (UInt64.ofNat s) =
      .ok (UInt64.ofNat (s % slotsPerEpoch p)) := by
  have hs_u : (UInt64.ofNat s).toNat = s := UInt64.toNat_ofNat_of_lt' hs
  have hspe_u : ((toEthLibPreset p).SLOTS_PER_EPOCH).toNat = slotsPerEpoch p := by
    rw [toEthLibPreset_slotsPerEpoch]
    exact UInt64.toNat_ofNat_of_lt' (slotsPerEpoch_lt p)
  have hpos := slotsPerEpoch_pos p
  have hspe_lt := slotsPerEpoch_lt p
  have hepoch : (EthLib.Consensus.computeEpochAtSlot (toEthLibPreset p) (UInt64.ofNat s)).toNat =
      s / slotsPerEpoch p := by
    unfold EthLib.Consensus.computeEpochAtSlot
    rw [UInt64.toNat_div, hs_u, hspe_u]
  have hmul_lt : (s / slotsPerEpoch p) * slotsPerEpoch p < 2 ^ 64 := by
    have := Nat.div_mul_le_self s (slotsPerEpoch p)
    omega
  have hmul_ok : EthLib.Consensus.computeStartSlotAtEpoch (toEthLibPreset p)
      (EthLib.Consensus.computeEpochAtSlot (toEthLibPreset p) (UInt64.ofNat s)) =
      .ok (UInt64.ofNat ((s / slotsPerEpoch p) * slotsPerEpoch p)) := by
    unfold EthLib.Consensus.computeStartSlotAtEpoch EthLib.Base.Uint64.mulChecked
    have hlt : (EthLib.Consensus.computeEpochAtSlot (toEthLibPreset p) (UInt64.ofNat s)).toNat *
        (toEthLibPreset p).SLOTS_PER_EPOCH.toNat < 2 ^ 64 := by
      rw [hepoch, hspe_u]; exact hmul_lt
    simp only [hlt, ↓reduceIte]
    congr 1
    apply UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq _)
    change ((EthLib.Consensus.computeEpochAtSlot (toEthLibPreset p) (UInt64.ofNat s)) *
        (toEthLibPreset p).SLOTS_PER_EPOCH).toNat =
      (UInt64.ofNat ((s / slotsPerEpoch p) * slotsPerEpoch p)).toNat
    rw [UInt64.toNat_mul, hepoch, hspe_u, Nat.mod_eq_of_lt hmul_lt,
      UInt64.toNat_ofNat_of_lt' hmul_lt]
  unfold EthLib.Consensus.computeSlotsSinceEpochStart
  change (do
    let start ← EthLib.Consensus.computeStartSlotAtEpoch (toEthLibPreset p)
      (EthLib.Consensus.computeEpochAtSlot (toEthLibPreset p) (UInt64.ofNat s))
    pure (UInt64.ofNat s - start)) = _
  rw [hmul_ok]
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
  congr 1
  have hle : UInt64.ofNat ((s / slotsPerEpoch p) * slotsPerEpoch p) ≤ UInt64.ofNat s := by
    change (UInt64.ofNat ((s / slotsPerEpoch p) * slotsPerEpoch p)).toNat ≤ (UInt64.ofNat s).toNat
    rw [UInt64.toNat_ofNat_of_lt' hmul_lt, hs_u]
    exact Nat.div_mul_le_self s (slotsPerEpoch p)
  have hmod_lt : s % slotsPerEpoch p < 2 ^ 64 := by
    have := Nat.mod_lt s hpos; omega
  apply UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq _)
  change (UInt64.ofNat s - UInt64.ofNat ((s / slotsPerEpoch p) * slotsPerEpoch p)).toNat =
    (UInt64.ofNat (s % slotsPerEpoch p)).toNat
  rw [UInt64.toNat_sub_of_le _ _ hle, hs_u, UInt64.toNat_ofNat_of_lt' hmul_lt,
    UInt64.toNat_ofNat_of_lt' hmod_lt]
  have hdivmod := Nat.div_add_mod s (slotsPerEpoch p)
  rw [Nat.mul_comm] at hdivmod
  omega

theorem ref_underflow {m : Memory} {a : Args}
    (hlt : storeTimeMs m a < genesisTimeMs m a) :
    ref m a = .error (.arith (.underflow (UInt64.ofNat (storeTimeMs m a)) (UInt64.ofNat (genesisTimeMs m a)))) := by
  have hget := getCurrentSlot_underflow (u64At_lt m _) (u64At_lt m _) hlt
    (storeAt a.preset m a.store) (storeAt_timeMs a.preset m a) (storeAt_genesisTimeMs a.preset m a) (configAt m a)
  unfold ref EthLib.Consensus.Store.onTickPerSlot
  change (storeAt a.preset m a.store).getCurrentSlot (configAt m a) >>= _ = _
  rw [hget]
  rfl

private theorem updateCheckpoints_fields {p : EthLib.Consensus.Preset}
    (s : EthLib.Consensus.Store p .phase0) (j f : EthLib.Consensus.Checkpoint) :
    (s.updateCheckpoints j f).timeMs = s.timeMs ∧
    (s.updateCheckpoints j f).proposerBoostRoot = s.proposerBoostRoot ∧
    (s.updateCheckpoints j f).justifiedCheckpoint =
      (if s.justifiedCheckpoint.epoch < j.epoch then j else s.justifiedCheckpoint) ∧
    (s.updateCheckpoints j f).finalizedCheckpoint =
      (if s.finalizedCheckpoint.epoch < f.epoch then f else s.finalizedCheckpoint) := by
  unfold EthLib.Consensus.Store.updateCheckpoints
  by_cases h1 : s.justifiedCheckpoint.epoch < j.epoch <;>
    by_cases h2 : s.finalizedCheckpoint.epoch < f.epoch <;>
    simp [h1, h2]

private theorem onTickPerSlot_ok_abstract {p : Preset}
    (s0 : EthLib.Consensus.Store (toEthLibPreset p) .phase0)
    (c : EthLib.Consensus.Config)
    (prev cur t : Nat)
    (hprev : prev < 2 ^ 64) (hcur : cur < 2 ^ 64)
    (hget1 : s0.getCurrentSlot c = .ok (UInt64.ofNat prev))
    (hget2 : ({ s0 with timeMs := UInt64.ofNat t }).getCurrentSlot c = .ok (UInt64.ofNat cur)) :
    ∃ s', s0.onTickPerSlot c (UInt64.ofNat t) = .ok s' ∧
      s'.timeMs = UInt64.ofNat t ∧
      s'.proposerBoostRoot = (if prev < cur then Vector.replicate 32 0 else s0.proposerBoostRoot) ∧
      s'.justifiedCheckpoint =
        (if prev < cur ∧ cur % slotsPerEpoch p = 0 then
          if s0.justifiedCheckpoint.epoch < s0.unrealizedJustifiedCheckpoint.epoch then
            s0.unrealizedJustifiedCheckpoint
          else s0.justifiedCheckpoint
        else s0.justifiedCheckpoint) ∧
      s'.finalizedCheckpoint =
        (if prev < cur ∧ cur % slotsPerEpoch p = 0 then
          if s0.finalizedCheckpoint.epoch < s0.unrealizedFinalizedCheckpoint.epoch then
            s0.unrealizedFinalizedCheckpoint
          else s0.finalizedCheckpoint
        else s0.finalizedCheckpoint) := by
  have hprev_u : (UInt64.ofNat prev).toNat = prev := UInt64.toNat_ofNat_of_lt' hprev
  have hcur_u : (UInt64.ofNat cur).toNat = cur := UInt64.toNat_ofNat_of_lt' hcur
  have hlt_slot : (UInt64.ofNat prev < UInt64.ofNat cur) ↔ prev < cur := by
    change (UInt64.ofNat prev).toNat < (UInt64.ofNat cur).toNat ↔ _
    rw [hprev_u, hcur_u]
  have hcs := computeSlotsSinceEpochStart_eq (p := p) hcur
  have hmod_lt : cur % slotsPerEpoch p < 2 ^ 64 := by
    have := Nat.mod_lt cur (slotsPerEpoch_pos p)
    have := slotsPerEpoch_lt p
    omega
  have hmod0_iff : (UInt64.ofNat (cur % slotsPerEpoch p) = 0) ↔ cur % slotsPerEpoch p = 0 := by
    constructor
    · intro h; have h' := congrArg UInt64.toNat h; rwa [UInt64.toNat_ofNat_of_lt' hmod_lt] at h'
    · intro h; simp [h]
  have hon : s0.onTickPerSlot c (UInt64.ofNat t) =
      if UInt64.ofNat prev < UInt64.ofNat cur ∧ UInt64.ofNat (cur % slotsPerEpoch p) = 0 then
        .ok ((if UInt64.ofNat prev < UInt64.ofNat cur then
          { s0 with timeMs := UInt64.ofNat t, proposerBoostRoot := Vector.replicate 32 0 }
        else { s0 with timeMs := UInt64.ofNat t }).updateCheckpoints
          (if UInt64.ofNat prev < UInt64.ofNat cur then
            { s0 with timeMs := UInt64.ofNat t, proposerBoostRoot := Vector.replicate 32 0 }
          else { s0 with timeMs := UInt64.ofNat t }).unrealizedJustifiedCheckpoint
          (if UInt64.ofNat prev < UInt64.ofNat cur then
            { s0 with timeMs := UInt64.ofNat t, proposerBoostRoot := Vector.replicate 32 0 }
          else { s0 with timeMs := UInt64.ofNat t }).unrealizedFinalizedCheckpoint)
      else .ok (if UInt64.ofNat prev < UInt64.ofNat cur then
        { s0 with timeMs := UInt64.ofNat t, proposerBoostRoot := Vector.replicate 32 0 }
      else { s0 with timeMs := UInt64.ofNat t }) := by
    unfold EthLib.Consensus.Store.onTickPerSlot
    change s0.getCurrentSlot c >>= _ = _
    rw [hget1]
    change ({ s0 with timeMs := UInt64.ofNat t }).getCurrentSlot c >>= _ = _
    rw [hget2]
    change (Except.mapError EthLib.Consensus.ForkChoiceError.arith
      (EthLib.Consensus.computeSlotsSinceEpochStart (toEthLibPreset p) (UInt64.ofNat cur)) >>= _) = _
    rw [hcs]
    rfl
  rw [hon]
  by_cases hnew : prev < cur
  · have hnew_u : UInt64.ofNat prev < UInt64.ofNat cur := hlt_slot.mpr hnew
    by_cases hmod : cur % slotsPerEpoch p = 0
    · simp only [hnew, hnew_u, hmod, and_self, ↓reduceIte]
      refine ⟨_, rfl, ?_⟩
      exact updateCheckpoints_fields
        { s0 with timeMs := UInt64.ofNat t, proposerBoostRoot := Vector.replicate 32 0 }
        s0.unrealizedJustifiedCheckpoint s0.unrealizedFinalizedCheckpoint
    · have hmod_nu : UInt64.ofNat (cur % slotsPerEpoch p) ≠ 0 := mt hmod0_iff.mp hmod
      simp only [hnew, hnew_u, hmod, hmod_nu, and_false, ↓reduceIte]
      exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩
  · have hnew_nu : ¬(UInt64.ofNat prev < UInt64.ofNat cur) := mt hlt_slot.mp hnew
    simp only [hnew, hnew_nu, false_and, ↓reduceIte]
    exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩

theorem ref_ok_fields {m : Memory} {a : Args}
    (ht_lt : a.timeMs < 2 ^ 64)
    (hprev_le : genesisTimeMs m a ≤ storeTimeMs m a)
    (hcurr_le : genesisTimeMs m a ≤ a.timeMs)
    (hnz : slotDurationMs m a ≠ 0) :
    ∃ s, ref m a = .ok s ∧
      s.timeMs = UInt64.ofNat a.timeMs ∧
      s.proposerBoostRoot =
        (if prevSlot m a < currSlot m a then Vector.replicate 32 0
         else rootAt m (a.store + STORE_PROPOSER_BOOST_ROOT_OFFSET)) ∧
      s.justifiedCheckpoint =
        (if prevSlot m a < currSlot m a ∧ currSlot m a % slotsPerEpoch a.preset = 0 then
          if u64At m (a.store + STORE_JUSTIFIED_CHECKPOINT_OFFSET) <
              u64At m (a.store + STORE_UNREALIZED_JUSTIFIED_CHECKPOINT_OFFSET) then
            UpdateCheckpoints.checkpointAt m (a.store + STORE_UNREALIZED_JUSTIFIED_CHECKPOINT_OFFSET)
          else UpdateCheckpoints.checkpointAt m (a.store + STORE_JUSTIFIED_CHECKPOINT_OFFSET)
        else UpdateCheckpoints.checkpointAt m (a.store + STORE_JUSTIFIED_CHECKPOINT_OFFSET)) ∧
      s.finalizedCheckpoint =
        (if prevSlot m a < currSlot m a ∧ currSlot m a % slotsPerEpoch a.preset = 0 then
          if u64At m (a.store + STORE_FINALIZED_CHECKPOINT_OFFSET) <
              u64At m (a.store + STORE_UNREALIZED_FINALIZED_CHECKPOINT_OFFSET) then
            UpdateCheckpoints.checkpointAt m (a.store + STORE_UNREALIZED_FINALIZED_CHECKPOINT_OFFSET)
          else UpdateCheckpoints.checkpointAt m (a.store + STORE_FINALIZED_CHECKPOINT_OFFSET)
        else UpdateCheckpoints.checkpointAt m (a.store + STORE_FINALIZED_CHECKPOINT_OFFSET)) := by
  have hget1 := getCurrentSlot_ok (u64At_lt m _) (u64At_lt m _) (u64At_lt m _) hprev_le hnz
    (storeAt a.preset m a.store) (storeAt_timeMs a.preset m a) (storeAt_genesisTimeMs a.preset m a)
    (configAt m a) (configAt_slotDurationMs m a)
  have hget2 := getCurrentSlot_ok ht_lt (u64At_lt m _) (u64At_lt m _) hcurr_le hnz
    { storeAt a.preset m a.store with timeMs := UInt64.ofNat a.timeMs }
    rfl (storeAt_genesisTimeMs a.preset m a)
    (configAt m a) (configAt_slotDurationMs m a)
  obtain ⟨s', hs', ht', hp', hj', hf'⟩ := onTickPerSlot_ok_abstract
    (storeAt a.preset m a.store) (configAt m a) (prevSlot m a) (currSlot m a) a.timeMs
    (prevSlot_lt m a) (currSlot_lt m a ht_lt) hget1 hget2
  have hj_lt :
      ((UpdateCheckpoints.checkpointAt m (a.store + STORE_JUSTIFIED_CHECKPOINT_OFFSET)).epoch <
        (UpdateCheckpoints.checkpointAt m (a.store + STORE_UNREALIZED_JUSTIFIED_CHECKPOINT_OFFSET)).epoch) ↔
      u64At m (a.store + STORE_JUSTIFIED_CHECKPOINT_OFFSET) <
        u64At m (a.store + STORE_UNREALIZED_JUSTIFIED_CHECKPOINT_OFFSET) := by
    simp [UpdateCheckpoints.checkpointAt, UpdateCheckpoints.CHECKPOINT_EPOCH_OFFSET,
      UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat_of_lt' (u64At_lt m _)]
  have hf_lt :
      ((UpdateCheckpoints.checkpointAt m (a.store + STORE_FINALIZED_CHECKPOINT_OFFSET)).epoch <
        (UpdateCheckpoints.checkpointAt m (a.store + STORE_UNREALIZED_FINALIZED_CHECKPOINT_OFFSET)).epoch) ↔
      u64At m (a.store + STORE_FINALIZED_CHECKPOINT_OFFSET) <
        u64At m (a.store + STORE_UNREALIZED_FINALIZED_CHECKPOINT_OFFSET) := by
    simp [UpdateCheckpoints.checkpointAt, UpdateCheckpoints.CHECKPOINT_EPOCH_OFFSET,
      UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat_of_lt' (u64At_lt m _)]
  rw [storeAt_proposerBoostRoot] at hp'
  simp only [storeAt_justified, storeAt_unrealizedJustified, hj_lt] at hj'
  simp only [storeAt_finalized, storeAt_unrealizedFinalized, hf_lt] at hf'
  exact ⟨s', hs', ht', hp', hj', hf'⟩

/-- Caller must:
- `store` points to an 8-byte aligned, non-wrapping `Store` buffer of at least `STORE_FIXED` (`2224`) bytes.
- `time_ms` is a 64-bit unsigned integer passed in a register with `store.genesis_time_ms ≤ time_ms`.
- `store.config.SLOT_DURATION_MS` is nonzero. -/
def entry (m : Memory) (a : Args) : Prop :=
  a.store % 8 = 0 ∧ Fits a.store STORE_FIXED ∧
  a.timeMs < 2 ^ 64 ∧
  genesisTimeMs m a ≤ a.timeMs ∧
  slotDurationMs m a ≠ 0

/-- Declared readable footprint: the `STORE_FIXED`-byte `Store` buffer. -/
def readable (_m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.store STORE_FIXED p

/-- Declared writable footprint: `store.time_ms` (`+8..+16`), `store.justified_checkpoint` and
`store.finalized_checkpoint` (`+24..+104`), and `store.proposer_boost_root` (`+184..+216`). -/
def writable (_m : Memory) (a : Args) (p : Address) : Prop :=
  Within (a.store + STORE_TIME_MS_OFFSET) 8 p ∨
  Within (a.store + STORE_JUSTIFIED_CHECKPOINT_OFFSET) (2 * CHECKPOINT_BYTES) p ∨
  Within (a.store + STORE_PROPOSER_BOOST_ROOT_OFFSET) PROPOSER_BOOST_ROOT_BYTES p

/-- Reference behaviour: matches `EthLib.Consensus.Store.onTickPerSlot`.
When `store.time_ms < store.genesis_time_ms` (`ref = .error _`), leaves memory unchanged;
otherwise updates `time_ms`, resets `proposer_boost_root` on a new slot, and updates
checkpoints from unrealized checkpoints on the first slot of a new epoch.
Void return ABI leaves `status` unconstrained. -/
def result (m : Memory) (a : Args) (_status : Nat) (m' : Memory) : Prop :=
  match ref m a with
  | .ok expected =>
      HoldsU64 m' (a.store + STORE_TIME_MS_OFFSET) expected.timeMs.toNat ∧
      HoldsRoot m' (a.store + STORE_PROPOSER_BOOST_ROOT_OFFSET) expected.proposerBoostRoot ∧
      UpdateCheckpoints.HoldsCheckpoint m' (a.store + STORE_JUSTIFIED_CHECKPOINT_OFFSET)
        expected.justifiedCheckpoint ∧
      UpdateCheckpoints.HoldsCheckpoint m' (a.store + STORE_FINALIZED_CHECKPOINT_OFFSET)
        expected.finalizedCheckpoint
  | .error _ => ∀ p, m' p = m p

/-- Documented stack bound per ISA (`docs/reference/fork-choice.md`). -/
def stackBytes : Isa → Nat
  | .x86_64 => 8
  | .arm64 => 0
  | .riscv64 => 0

/-- ISA-independent contract for `lantern_on_tick_per_slot` (`ARCHITECTURE.md` section 8). -/
def spec : Spec Args where
  name := "lantern_on_tick_per_slot"
  entry := entry
  readable := readable
  writable := writable
  state := fun _ _ _ => False
  resourceFootprint := fun _ _ _ => False
  result := result
  sufficient := fun _ _ => False
  secret := fun _ _ _ => False
  callees := ["lantern_update_checkpoints"]
  effects := fun _ _ _ effs => effs = []
  stackBound isa _ _ := stackBytes isa

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro _ _ _ _ _ hs _
  cases hs

end Lantern.Reference.OnTickPerSlot
