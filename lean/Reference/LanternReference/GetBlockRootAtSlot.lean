import LanternReference.Common
import EthLib.Consensus.Accessors

/-!
EthLib-backed reference and ISA-independent contract for `lantern_get_block_root_at_slot`
(`docs/reference/helpers.md`, `EthLib.Consensus.getBlockRootAtSlot`).

Role: L1. Leaf function across all 8 forks (`phase0`..`gloas`) and both presets (`mainnet`/`minimal`).
Arguments: `(state, slot, out)` where `state` points to a `BeaconState` buffer
(preset-dependent fixed size ≥ `beaconStateMinBytes preset`), `slot` points to an
8-byte `u64`, and `out` points to a 32-byte `Bytes32` output buffer.
Returns `Status.OK` (0) and copies `state.block_roots[slot % SLOTS_PER_HISTORICAL_ROOT]` to `out`
when `slot < state.slot ≤ slot + SLOTS_PER_HISTORICAL_ROOT`; otherwise returns
`Status.INVALID_BLOCK_ROOT_SLOT` (2) leaving `out` unchanged.
-/
namespace Lantern.Reference.GetBlockRootAtSlot

open Lantern.Reference Lantern.Contract Lantern.Models

/-- ABI and preset arguments of `lantern_get_block_root_at_slot(state, slot, out)`. -/
structure Args where
  preset : Preset
  state : Nat
  slot : Nat
  out : Nat
  deriving DecidableEq, Repr

/-- Extract the pointer argument list in core ABI order. -/
def argsList (a : Args) : List Nat := [a.state, a.slot, a.out]

/-- Map `Lantern.Models.Preset` to `EthLib.Consensus.Preset`. -/
def toEthLibPreset : Preset → EthLib.Consensus.Preset
  | .mainnet => EthLib.Consensus.Preset.mainnet
  | .minimal => EthLib.Consensus.Preset.minimal

/-- Byte offset of `BeaconState.slot` (`include/types.inc`), invariant across all 8 forks and both presets. -/
def beaconStateSlotOffset : Nat := 0x30

/-- Byte offset of `BeaconState.block_roots` (`include/types.inc`), invariant across all 8 forks and both presets. -/
def beaconStateBlockRootsOffset : Nat := 0xb8

/-- Number of entries in `BeaconState.block_roots` (`SLOTS_PER_HISTORICAL_ROOT`). -/
def slotsPerHistoricalRoot : Preset → Nat
  | .mainnet => 8192
  | .minimal => 64

/-- Minimum fixed-part byte size of a valid `BeaconState` (`phase0` fixed size,
covering `slot`, `block_roots`, and `finalized_checkpoint`). -/
def beaconStateMinBytes : Preset → Nat
  | .mainnet => 0x2901e8
  | .minimal => 0x1be8

private theorem readLE_lt (m : Memory) (a : Nat) : ∀ w, readLE m a w < 256 ^ w
  | 0 => by simp [readLE]
  | w + 1 => by
    have ih := readLE_lt m (a + 1) w
    have hb : (byteAt m a).toNat < 256 := (byteAt m a).toBitVec.isLt
    simp only [readLE, Nat.pow_succ]
    omega

theorem u64At_lt (m : Memory) (a : Nat) : u64At m a < 2 ^ 64 := by
  have h := readLE_lt m a 8
  simpa [u64At] using h

private theorem not_since_altair {added : EthLib.Base.Fork}
    (later : .altair ≤ added) (since : added ≤ .phase0) : False :=
  Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (by decide : EthLib.Base.Fork.phase0 < .altair)
    (Nat.le_trans later since))

/-- Construct an `EthLib.Consensus.BeaconState` from memory at `a`, populating `slot` from
`a + beaconStateSlotOffset` and `blockRoots` from
`[a + beaconStateBlockRootsOffset, a + beaconStateBlockRootsOffset + 32 * slotsPerHistoricalRoot p)`. -/
def stateAt (p : Preset) (m : Memory) (a : Nat) :
    EthLib.Consensus.BeaconState (toEthLibPreset p) .phase0 where
  genesisTime := 0
  genesisValidatorsRoot := Vector.replicate 32 0
  slot := UInt64.ofNat (u64At m (a + beaconStateSlotOffset))
  forkVersions := ⟨Vector.replicate 4 0, Vector.replicate 4 0, 0⟩
  latestBlockHeader := ⟨0, 0, Vector.replicate 32 0, Vector.replicate 32 0, Vector.replicate 32 0⟩
  blockRoots := .ofVector (Vector.ofFn fun idx : Fin (toEthLibPreset p).SLOTS_PER_HISTORICAL_ROOT.toNat =>
    Vector.ofFn fun b : Fin 32 => byteAt m (a + beaconStateBlockRootsOffset + 32 * idx.val + b.val))
  stateRoots := .ofVector (Vector.replicate _ (Vector.replicate 32 0))
  historicalRoots := ⟨#[], by simp⟩
  eth1Data := fun _ => ⟨Vector.replicate 32 0, 0, Vector.replicate 32 0⟩
  eth1DataVotes := fun _ => ⟨#[], by simp⟩
  eth1DepositIndex := fun _ => 0
  validators := .ofData #[] (by cases p <;> decide)
  balances := ⟨#[], by cases p <;> decide⟩
  randaoMixes := .ofVector (Vector.replicate _ (Vector.replicate 32 0))
  slashings := .ofVector (Vector.replicate _ 0)
  previousEpochAttestations := fun _ => ⟨#[], by simp⟩
  currentEpochAttestations := fun _ => ⟨#[], by simp⟩
  previousEpochParticipation := fun s => (not_since_altair (by decide) s).elim
  currentEpochParticipation := fun s => (not_since_altair (by decide) s).elim
  justificationBits := ⟨Vector.replicate _ false⟩
  previousJustifiedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  currentJustifiedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  finalizedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  inactivityScores := fun s => (not_since_altair (by decide) s).elim
  currentSyncCommittee := fun s => (not_since_altair (by decide) s).elim
  nextSyncCommittee := fun s => (not_since_altair (by decide) s).elim
  latestExecutionPayloadHeader := fun d => (not_since_altair (by decide) d.1).elim
  latestBlockHash := fun s => (not_since_altair (by decide) s).elim
  nextWithdrawalIndex := fun s => (not_since_altair (by decide) s).elim
  nextWithdrawalValidatorIndex := fun s => (not_since_altair (by decide) s).elim
  historicalSummaries := fun s => (not_since_altair (by decide) s).elim
  depositRequestsStartIndex := fun d => (not_since_altair (by decide) d.1).elim
  depositBalanceToConsume := fun s => (not_since_altair (by decide) s).elim
  exitBalanceToConsume := fun s => (not_since_altair (by decide) s).elim
  earliestExitEpoch := fun s => (not_since_altair (by decide) s).elim
  consolidationBalanceToConsume := fun s => (not_since_altair (by decide) s).elim
  earliestConsolidationEpoch := fun s => (not_since_altair (by decide) s).elim
  pendingDeposits := fun s => (not_since_altair (by decide) s).elim
  pendingPartialWithdrawals := fun s => (not_since_altair (by decide) s).elim
  pendingConsolidations := fun s => (not_since_altair (by decide) s).elim
  proposerLookahead := fun s => (not_since_altair (by decide) s).elim
  builders := fun s => (not_since_altair (by decide) s).elim
  nextWithdrawalBuilderIndex := fun s => (not_since_altair (by decide) s).elim
  executionPayloadAvailability := fun s => (not_since_altair (by decide) s).elim
  builderPendingPayments := fun s => (not_since_altair (by decide) s).elim
  builderPendingWithdrawals := fun s => (not_since_altair (by decide) s).elim
  latestExecutionPayloadBid := fun s => (not_since_altair (by decide) s).elim
  payloadExpectedWithdrawals := fun s => (not_since_altair (by decide) s).elim
  ptcWindow := fun s => (not_since_altair (by decide) s).elim

theorem slotsPerHistoricalRoot_eq (p : Preset) :
    (toEthLibPreset p).SLOTS_PER_HISTORICAL_ROOT.toNat = slotsPerHistoricalRoot p := by
  cases p <;> decide

private theorem slotsRoot_ne_zero (p : Preset) :
    (toEthLibPreset p).SLOTS_PER_HISTORICAL_ROOT ≠ 0 := by
  cases p <;> decide

private theorem uint64_ofNat_toNat_eq (n : Nat) (h : n < 2 ^ 64) :
    (UInt64.ofNat n).toNat = n := by
  simp [Nat.mod_eq_of_lt h]

/-- Expected 32-byte block root at `slot % SLOTS_PER_HISTORICAL_ROOT`. -/
def blockRootBytes (m : Memory) (a : Args) : ByteArray :=
  ⟨(Vector.ofFn fun b : Fin 32 =>
    byteAt m (a.state + beaconStateBlockRootsOffset +
      32 * (u64At m a.slot % slotsPerHistoricalRoot a.preset) + b.val)).toArray⟩

theorem blockRootBytes_size (m : Memory) (a : Args) :
    (blockRootBytes m a).size = 32 := by
  simp [blockRootBytes, ByteArray.size]

theorem blockRootBytes_get (m : Memory) (a : Args) (i : Fin 32) :
    (blockRootBytes m a)[i.val]'(by rw [blockRootBytes_size]; exact i.isLt) =
      byteAt m (a.state + beaconStateBlockRootsOffset +
        32 * (u64At m a.slot % slotsPerHistoricalRoot a.preset) + i.val) := by
  change (ByteArray.mk _).get i.val _ = _
  simp [ByteArray.get]

theorem blockRootBytes_get_fin (m : Memory) (a : Args) (i : Fin (blockRootBytes m a).size) :
    (blockRootBytes m a)[i] =
      byteAt m (a.state + beaconStateBlockRootsOffset +
        32 * (u64At m a.slot % slotsPerHistoricalRoot a.preset) + i.val) := by
  have hi32 : i.val < 32 := Nat.lt_of_lt_of_eq i.isLt (blockRootBytes_size m a)
  exact blockRootBytes_get m a ⟨i.val, hi32⟩

/-- EthLib reference call: `EthLib.Consensus.getBlockRootAtSlot`. -/
def ethLibBlockRootAtSlot (m : Memory) (a : Args) :
    Except EthLib.Consensus.AccessorError ByteArray :=
  (EthLib.Consensus.getBlockRootAtSlot
    (stateAt a.preset m a.state) (UInt64.ofNat (u64At m a.slot))).map fun r => ⟨r.toArray⟩

/-- Exact natural-number range condition `slot < state.slot ≤ slot + SLOTS_PER_HISTORICAL_ROOT`. -/
def inWindow (m : Memory) (a : Args) : Prop :=
  u64At m a.slot < u64At m (a.state + beaconStateSlotOffset) ∧
  u64At m (a.state + beaconStateSlotOffset) - u64At m a.slot ≤ slotsPerHistoricalRoot a.preset

instance (m : Memory) (a : Args) : Decidable (inWindow m a) := by
  unfold inWindow; infer_instance

private theorem addChecked_slot_ok (p : Preset) (slot : Nat)
    (hsl : slot < 2 ^ 64) (hnoOv : slot + slotsPerHistoricalRoot p < 2 ^ 64) :
    EthLib.Base.Uint64.addChecked (UInt64.ofNat slot) (toEthLibPreset p).SLOTS_PER_HISTORICAL_ROOT =
      .ok (UInt64.ofNat slot + (toEthLibPreset p).SLOTS_PER_HISTORICAL_ROOT) := by
  unfold EthLib.Base.Uint64.addChecked
  have hs : (UInt64.ofNat slot).toNat = slot := uint64_ofNat_toNat_eq slot hsl
  have hn : (toEthLibPreset p).SLOTS_PER_HISTORICAL_ROOT.toNat = slotsPerHistoricalRoot p :=
    slotsPerHistoricalRoot_eq p
  have hsum : (UInt64.ofNat slot).toNat + (toEthLibPreset p).SLOTS_PER_HISTORICAL_ROOT.toNat < 2 ^ 64 := by
    rw [hs, hn]; exact hnoOv
  simp only [hsum, ↓reduceIte]

private theorem addChecked_slot_err (p : Preset) (slot : Nat)
    (hsl : slot < 2 ^ 64) (hOv : 2 ^ 64 ≤ slot + slotsPerHistoricalRoot p) :
    EthLib.Base.Uint64.addChecked (UInt64.ofNat slot) (toEthLibPreset p).SLOTS_PER_HISTORICAL_ROOT =
      .error .overflow := by
  unfold EthLib.Base.Uint64.addChecked
  have hs : (UInt64.ofNat slot).toNat = slot := uint64_ofNat_toNat_eq slot hsl
  have hn : (toEthLibPreset p).SLOTS_PER_HISTORICAL_ROOT.toNat = slotsPerHistoricalRoot p :=
    slotsPerHistoricalRoot_eq p
  have hsum : ¬((UInt64.ofNat slot).toNat + (toEthLibPreset p).SLOTS_PER_HISTORICAL_ROOT.toNat < 2 ^ 64) := by
    rw [hs, hn]; omega
  simp only [hsum, ↓reduceIte]

theorem ethLibBlockRootAtSlot_eq_ok (m : Memory) (a : Args)
    (hwin : inWindow m a)
    (hnoOv : u64At m a.slot + slotsPerHistoricalRoot a.preset < 2 ^ 64) :
    ethLibBlockRootAtSlot m a = .ok (blockRootBytes m a) := by
  have hsl : u64At m a.slot < 2 ^ 64 := u64At_lt m a.slot
  have hst : u64At m (a.state + beaconStateSlotOffset) < 2 ^ 64 :=
    u64At_lt m (a.state + beaconStateSlotOffset)
  have hs_nat : (UInt64.ofNat (u64At m a.slot)).toNat = u64At m a.slot :=
    uint64_ofNat_toNat_eq _ hsl
  have hst_nat : (UInt64.ofNat (u64At m (a.state + beaconStateSlotOffset))).toNat =
      u64At m (a.state + beaconStateSlotOffset) :=
    uint64_ofNat_toNat_eq _ hst
  have hlt_u : UInt64.ofNat (u64At m a.slot) < UInt64.ofNat (u64At m (a.state + beaconStateSlotOffset)) := by
    rw [UInt64.lt_iff_toNat_lt, hs_nat, hst_nat]
    exact hwin.1
  have hsum_nat : (UInt64.ofNat (u64At m a.slot) +
      (toEthLibPreset a.preset).SLOTS_PER_HISTORICAL_ROOT).toNat =
      u64At m a.slot + slotsPerHistoricalRoot a.preset := by
    rw [UInt64.toNat_add, hs_nat, slotsPerHistoricalRoot_eq, Nat.mod_eq_of_lt hnoOv]
  have hle_u : UInt64.ofNat (u64At m (a.state + beaconStateSlotOffset)) ≤
      UInt64.ofNat (u64At m a.slot) + (toEthLibPreset a.preset).SLOTS_PER_HISTORICAL_ROOT := by
    rw [UInt64.le_iff_toNat_le, hst_nat, hsum_nat]
    have := hwin.2
    omega
  have hadd := addChecked_slot_ok a.preset (u64At m a.slot) hsl hnoOv
  have hmod :
      ((UInt64.ofNat (u64At m a.slot) % (toEthLibPreset a.preset).SLOTS_PER_HISTORICAL_ROOT).toNat) =
        u64At m a.slot % slotsPerHistoricalRoot a.preset := by
    rw [UInt64.toNat_mod, hs_nat, slotsPerHistoricalRoot_eq]
  unfold ethLibBlockRootAtSlot EthLib.Consensus.getBlockRootAtSlot EthLib.Consensus.liftArith
    EthLib.Consensus.readCircular
  simp only [stateAt, hlt_u, hadd, hle_u, ↓reduceIte, bind, Except.bind,
    Except.mapError, Except.map]
  rw [dite_eq_right (slotsRoot_ne_zero a.preset)]
  dsimp only [EthLib.Serialization.Ssz.RootedVector.ofVector]
  simp [hmod, blockRootBytes]

theorem ethLibBlockRootAtSlot_eq_outOfRange (m : Memory) (a : Args)
    (hout : ¬inWindow m a) :
    ∃ s1 s2, ethLibBlockRootAtSlot m a = .error (.slotOutOfRange s1 s2) := by
  have hsl : u64At m a.slot < 2 ^ 64 := u64At_lt m a.slot
  have hst : u64At m (a.state + beaconStateSlotOffset) < 2 ^ 64 :=
    u64At_lt m (a.state + beaconStateSlotOffset)
  have hs_nat : (UInt64.ofNat (u64At m a.slot)).toNat = u64At m a.slot :=
    uint64_ofNat_toNat_eq _ hsl
  have hst_nat : (UInt64.ofNat (u64At m (a.state + beaconStateSlotOffset))).toNat =
      u64At m (a.state + beaconStateSlotOffset) :=
    uint64_ofNat_toNat_eq _ hst
  by_cases hlt : u64At m a.slot < u64At m (a.state + beaconStateSlotOffset)
  · have hgt : slotsPerHistoricalRoot a.preset < u64At m (a.state + beaconStateSlotOffset) - u64At m a.slot := by
      unfold inWindow at hout; omega
    have hnoOv : u64At m a.slot + slotsPerHistoricalRoot a.preset < 2 ^ 64 := by omega
    have hlt_u : UInt64.ofNat (u64At m a.slot) < UInt64.ofNat (u64At m (a.state + beaconStateSlotOffset)) := by
      rw [UInt64.lt_iff_toNat_lt, hs_nat, hst_nat]; exact hlt
    have hsum_nat : (UInt64.ofNat (u64At m a.slot) +
        (toEthLibPreset a.preset).SLOTS_PER_HISTORICAL_ROOT).toNat =
        u64At m a.slot + slotsPerHistoricalRoot a.preset := by
      rw [UInt64.toNat_add, hs_nat, slotsPerHistoricalRoot_eq, Nat.mod_eq_of_lt hnoOv]
    have hnle_u : ¬(UInt64.ofNat (u64At m (a.state + beaconStateSlotOffset)) ≤
        UInt64.ofNat (u64At m a.slot) + (toEthLibPreset a.preset).SLOTS_PER_HISTORICAL_ROOT) := by
      rw [UInt64.le_iff_toNat_le, hst_nat, hsum_nat]; omega
    have hadd := addChecked_slot_ok a.preset (u64At m a.slot) hsl hnoOv
    unfold ethLibBlockRootAtSlot EthLib.Consensus.getBlockRootAtSlot EthLib.Consensus.liftArith
    simp only [stateAt, hlt_u, hadd, hnle_u, ↓reduceIte, bind, Except.bind,
      Except.mapError, Except.map, throw]
    exact ⟨_, _, rfl⟩
  · have hnlt_u : ¬(UInt64.ofNat (u64At m a.slot) < UInt64.ofNat (u64At m (a.state + beaconStateSlotOffset))) := by
      rw [UInt64.lt_iff_toNat_lt, hs_nat, hst_nat]; exact hlt
    unfold ethLibBlockRootAtSlot EthLib.Consensus.getBlockRootAtSlot
    simp only [stateAt, hnlt_u, ↓reduceIte, bind, Except.bind, Except.map, throw]
    exact ⟨_, _, rfl⟩

theorem ethLibBlockRootAtSlot_eq_overflow (m : Memory) (a : Args)
    (hwin : inWindow m a)
    (hOv : 2 ^ 64 ≤ u64At m a.slot + slotsPerHistoricalRoot a.preset) :
    ethLibBlockRootAtSlot m a = .error (.arith .overflow) := by
  have hsl : u64At m a.slot < 2 ^ 64 := u64At_lt m a.slot
  have hst : u64At m (a.state + beaconStateSlotOffset) < 2 ^ 64 :=
    u64At_lt m (a.state + beaconStateSlotOffset)
  have hs_nat : (UInt64.ofNat (u64At m a.slot)).toNat = u64At m a.slot :=
    uint64_ofNat_toNat_eq _ hsl
  have hst_nat : (UInt64.ofNat (u64At m (a.state + beaconStateSlotOffset))).toNat =
      u64At m (a.state + beaconStateSlotOffset) :=
    uint64_ofNat_toNat_eq _ hst
  have hlt_u : UInt64.ofNat (u64At m a.slot) < UInt64.ofNat (u64At m (a.state + beaconStateSlotOffset)) := by
    rw [UInt64.lt_iff_toNat_lt, hs_nat, hst_nat]; exact hwin.1
  have hadd := addChecked_slot_err a.preset (u64At m a.slot) hsl hOv
  unfold ethLibBlockRootAtSlot EthLib.Consensus.getBlockRootAtSlot EthLib.Consensus.liftArith
  simp only [stateAt, hlt_u, hadd, ↓reduceIte, bind, Except.bind, Except.mapError, Except.map]

/-- Caller must:
- `state` is an 8-byte aligned, non-wrapping `BeaconState` buffer of at least
  `beaconStateMinBytes a.preset` bytes.
- `slot` is an 8-byte aligned, non-wrapping 8-byte `u64` buffer.
- `out` is an 8-byte aligned, non-wrapping 32-byte `Bytes32` output buffer.
- `out` is byte-disjoint from `state` and `slot`. -/
def entry (_m : Memory) (a : Args) : Prop :=
  a.state % 8 = 0 ∧ Fits a.state (beaconStateMinBytes a.preset) ∧
  a.slot % 8 = 0 ∧ Fits a.slot 8 ∧
  a.out % 8 = 0 ∧ Fits a.out 32 ∧
  Apart a.out 32 a.state (beaconStateMinBytes a.preset) ∧
  Apart a.out 32 a.slot 8

/-- Declared readable footprint: the `state` fixed prefix and `slot` input buffer. -/
def readable (_m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.state (beaconStateMinBytes a.preset) p ∨ Within a.slot 8 p

/-- Declared writable footprint: the 32-byte `out` buffer. -/
def writable (_m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.out 32 p

/-- Reference behaviour backed by `EthLib.Consensus.getBlockRootAtSlot`:
returns `LANTERN_OK` (`0`) and writes `block_roots[slot % SLOTS_PER_HISTORICAL_ROOT]` to `out`
when `slot < state.slot ≤ slot + SLOTS_PER_HISTORICAL_ROOT` (noting that when `slot < state.slot`
and `2^64 ≤ slot + SLOTS_PER_HISTORICAL_ROOT`, `state.slot < 2^64 ≤ slot + SLOTS_PER_HISTORICAL_ROOT`
holds unconditionally in `ℕ` while `EthLib` reports `addChecked` overflow); otherwise returns
`LANTERN_INVALID_BLOCK_ROOT_SLOT` (`2`) leaving `out` unchanged. -/
def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  match ethLibBlockRootAtSlot m a with
  | .ok root => status = Status.OK ∧ HoldsBytes m' a.out root
  | .error (.slotOutOfRange _ _) =>
      status = Status.INVALID_BLOCK_ROOT_SLOT ∧ SameBytes m m' a.out 32
  | .error (.arith .overflow) =>
      status = Status.OK ∧ HoldsBytes m' a.out (blockRootBytes m a)
  | .error _ => False

theorem result_ok_iff (m : Memory) (a : Args) (status : Nat) (m' : Memory)
    (hwin : inWindow m a) :
    result m a status m' ↔ status = Status.OK ∧ HoldsBytes m' a.out (blockRootBytes m a) := by
  unfold result
  by_cases hnoOv : u64At m a.slot + slotsPerHistoricalRoot a.preset < 2 ^ 64
  · rw [ethLibBlockRootAtSlot_eq_ok m a hwin hnoOv]
  · rw [ethLibBlockRootAtSlot_eq_overflow m a hwin (by omega)]

theorem result_err_iff (m : Memory) (a : Args) (status : Nat) (m' : Memory)
    (hout : ¬inWindow m a) :
    result m a status m' ↔
      status = Status.INVALID_BLOCK_ROOT_SLOT ∧ SameBytes m m' a.out 32 := by
  unfold result
  obtain ⟨s1, s2, hs⟩ := ethLibBlockRootAtSlot_eq_outOfRange m a hout
  rw [hs]

/-- Function contract for `lantern_get_block_root_at_slot` (`ARCHITECTURE.md` section 8). -/
def spec : Spec Args where
  name := "lantern_get_block_root_at_slot"
  entry := entry
  readable := readable
  writable := writable
  state := fun _ _ _ => False
  result := result
  sufficient := fun _ _ => True
  secret := fun _ _ _ => False
  callees := []
  stackBound
    | .x86_64, _, _ => 8
    | .arm64, _, _ => 0
    | .riscv64, _, _ => 0

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a s m' _ _ h
  dsimp only [spec] at h
  by_cases hwin : inWindow m a
  · rw [result_ok_iff m a s m' hwin] at h
    rw [h.1]; decide
  · rw [result_err_iff m a s m' hwin] at h
    rw [h.1]; decide

end Lantern.Reference.GetBlockRootAtSlot
