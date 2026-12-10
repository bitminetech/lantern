import LanternReference.Common
import EthLib.Consensus.Accessors

/-!
EthLib-backed reference and ISA-independent contract for `lantern_get_randao_mix`
(`docs/reference/helpers.md`, `EthLib.Consensus.getRandaoMix`).

Role: L1. Leaf function. Status `LANTERN_OK` (0) always.
Arguments: `(state, epoch, out)` where `state` points to a `BeaconState` buffer
(preset-dependent fixed size ≥ `beaconStateMinBytes preset`), `epoch` points to an
8-byte `u64`, and `out` points to a 32-byte `Bytes32` output buffer.
-/
namespace Lantern.Reference.GetRandaoMix

open Lantern.Reference Lantern.Contract Lantern.Models

/-- ABI and preset arguments of `lantern_get_randao_mix(state, epoch, out)`. -/
structure Args where
  preset : Preset
  state : Nat
  epoch : Nat
  out : Nat
  deriving DecidableEq, Repr

/-- Extract the pointer argument list in core ABI order. -/
def argsList (a : Args) : List Nat := [a.state, a.epoch, a.out]

/-- Map `Lantern.Models.Preset` to `EthLib.Consensus.Preset`. -/
def toEthLibPreset : Preset → EthLib.Consensus.Preset
  | .mainnet => EthLib.Consensus.Preset.mainnet
  | .minimal => EthLib.Consensus.Preset.minimal

/-- Byte offset of `BeaconState.randao_mixes` (`BeaconState_randao_mixes` in `include/lantern.inc`),
invariant across all 8 forks (`phase0`..`gloas`) and parameterized by preset. -/
def randaoMixesOffset : Preset → Nat
  | .mainnet => 0x80148
  | .minimal => 0x1148

/-- Number of entries in `BeaconState.randao_mixes` (`EPOCHS_PER_HISTORICAL_VECTOR`). -/
def epochsPerHistoricalVector : Preset → Nat
  | .mainnet => 65536
  | .minimal => 64

/-- Minimum fixed-part byte size of a valid `BeaconState` (`phase0` fixed size,
covering `randao_mixes` and `finalized_checkpoint`). -/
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

/-- Construct an `EthLib.Consensus.BeaconState` from memory at `a`, populating
`randaoMixes` from `[a + randaoMixesOffset p, a + randaoMixesOffset p + 32 * epochsPerHistoricalVector p)`. -/
def stateAt (p : Preset) (m : Memory) (a : Nat) :
    EthLib.Consensus.BeaconState (toEthLibPreset p) .phase0 where
  genesisTime := 0
  genesisValidatorsRoot := Vector.replicate 32 0
  slot := 0
  forkVersions := ⟨Vector.replicate 4 0, Vector.replicate 4 0, 0⟩
  latestBlockHeader := ⟨0, 0, Vector.replicate 32 0, Vector.replicate 32 0, Vector.replicate 32 0⟩
  blockRoots := .ofVector (Vector.replicate _ (Vector.replicate 32 0))
  stateRoots := .ofVector (Vector.replicate _ (Vector.replicate 32 0))
  historicalRoots := ⟨#[], by simp⟩
  eth1Data := fun _ => ⟨Vector.replicate 32 0, 0, Vector.replicate 32 0⟩
  eth1DataVotes := fun _ => ⟨#[], by simp⟩
  eth1DepositIndex := fun _ => 0
  validators := .ofData #[] (by cases p <;> decide)
  balances := ⟨#[], by cases p <;> decide⟩
  randaoMixes := .ofVector (Vector.ofFn fun idx : Fin (toEthLibPreset p).EPOCHS_PER_HISTORICAL_VECTOR.toNat =>
    Vector.ofFn fun b : Fin 32 => byteAt m (a + randaoMixesOffset p + 32 * idx.val + b.val))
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

/-- EthLib reference 32-byte RANDAO mix: `EthLib.Consensus.getRandaoMix`. -/
def randaoMixBytes (m : Memory) (a : Args) : ByteArray :=
  match EthLib.Consensus.getRandaoMix
      (stateAt a.preset m a.state) (UInt64.ofNat (u64At m a.epoch)) with
  | .ok mix => ⟨mix.toArray⟩
  | .error _ => ByteArray.mk (Array.replicate 32 0)

theorem epochsPerHistoricalVector_eq (p : Preset) :
    (toEthLibPreset p).EPOCHS_PER_HISTORICAL_VECTOR.toNat = epochsPerHistoricalVector p := by
  cases p <;> decide

private theorem epochsVec_ne_zero (p : Preset) :
    (toEthLibPreset p).EPOCHS_PER_HISTORICAL_VECTOR ≠ 0 := by
  cases p <;> decide

private theorem uint64_ofNat_toNat_eq (n : Nat) (h : n < 2 ^ 64) :
    (UInt64.ofNat n).toNat = n := by
  simp [Nat.mod_eq_of_lt h]

theorem randaoMixBytes_eq (m : Memory) (a : Args) :
    randaoMixBytes m a =
      ⟨(Vector.ofFn fun b : Fin 32 =>
        byteAt m (a.state + randaoMixesOffset a.preset +
          32 * (u64At m a.epoch % epochsPerHistoricalVector a.preset) + b.val)).toArray⟩ := by
  unfold randaoMixBytes EthLib.Consensus.getRandaoMix EthLib.Consensus.readCircular
  rw [dite_eq_right (epochsVec_ne_zero a.preset)]
  dsimp only [stateAt, EthLib.Serialization.Ssz.RootedVector.ofVector]
  have hmod :
      ((UInt64.ofNat (u64At m a.epoch) % (toEthLibPreset a.preset).EPOCHS_PER_HISTORICAL_VECTOR).toNat) =
        u64At m a.epoch % epochsPerHistoricalVector a.preset := by
    rw [UInt64.toNat_mod, uint64_ofNat_toNat_eq _ (u64At_lt m a.epoch),
      epochsPerHistoricalVector_eq]
  simp [hmod]

theorem randaoMixBytes_size (m : Memory) (a : Args) :
    (randaoMixBytes m a).size = 32 := by
  rw [randaoMixBytes_eq]
  simp [ByteArray.size]

theorem randaoMixBytes_get (m : Memory) (a : Args) (i : Fin 32) :
    (randaoMixBytes m a)[i.val]'(by rw [randaoMixBytes_size]; exact i.isLt) =
      byteAt m (a.state + randaoMixesOffset a.preset +
        32 * (u64At m a.epoch % epochsPerHistoricalVector a.preset) + i.val) := by
  have h1 : ∀ (bs : ByteArray) (hsz : bs.size = 32),
      bs = ⟨(Vector.ofFn fun b : Fin 32 =>
        byteAt m (a.state + randaoMixesOffset a.preset +
          32 * (u64At m a.epoch % epochsPerHistoricalVector a.preset) + b.val)).toArray⟩ →
      bs[i.val]'(by rw [hsz]; exact i.isLt) =
        byteAt m (a.state + randaoMixesOffset a.preset +
          32 * (u64At m a.epoch % epochsPerHistoricalVector a.preset) + i.val) := by
    rintro bs hsz rfl
    change (ByteArray.mk _).get i.val _ = _
    simp [ByteArray.get]
  exact h1 (randaoMixBytes m a) (randaoMixBytes_size m a) (randaoMixBytes_eq m a)

/-- Caller must:
- `state` is an 8-byte aligned, non-wrapping `BeaconState` buffer of at least
  `beaconStateMinBytes a.preset` bytes.
- `epoch` is an 8-byte aligned, non-wrapping 8-byte `u64` buffer.
- `out` is an 8-byte aligned, non-wrapping 32-byte `Bytes32` output buffer.
- `out` is byte-disjoint from `state` and `epoch`. -/
def entry (_m : Memory) (a : Args) : Prop :=
  a.state % 8 = 0 ∧ Fits a.state (beaconStateMinBytes a.preset) ∧
  a.epoch % 8 = 0 ∧ Fits a.epoch 8 ∧
  a.out % 8 = 0 ∧ Fits a.out 32 ∧
  Apart a.out 32 a.state (beaconStateMinBytes a.preset) ∧
  Apart a.out 32 a.epoch 8

/-- Declared readable footprint: the `state` fixed prefix and `epoch` input buffer. -/
def readable (_m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.state (beaconStateMinBytes a.preset) p ∨ Within a.epoch 8 p

/-- Declared writable footprint: the 32-byte `out` buffer. -/
def writable (_m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.out 32 p

/-- Reference behaviour: always returns `LANTERN_OK` (0) and writes the 32-byte RANDAO mix
(`EthLib.Consensus.getRandaoMix`) to `out`. -/
def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧ HoldsBytes m' a.out (randaoMixBytes m a)

/-- Function contract for `lantern_get_randao_mix` (`ARCHITECTURE.md` section 8). -/
def spec : Spec Args where
  name := "lantern_get_randao_mix"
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
  rw [h.1]
  decide

end Lantern.Reference.GetRandaoMix
