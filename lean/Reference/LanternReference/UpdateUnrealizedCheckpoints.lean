import EthLib.Consensus.ForkChoice.Handlers
import LanternReference.Common

/-!
EthLib-backed reference and ISA-independent `Lantern.Contract.Spec` for
`lantern_update_unrealized_checkpoints` (`docs/reference/fork-choice.md`,
`EthLib.Consensus.Store.updateUnrealizedCheckpoints`).

Role: L1. Leaf function (`<fork>.o`, phase0..gloas × 2 presets).
Void return ABI (`rax` holds `store + 144` on x86-64; `x0`/`a0` hold `store` on ARM64/RISC-V;
status unconstrained in `Spec.result`, `Spec.state := fun _ _ _ => False`).
Arguments: `(store, justified, finalized)` where `store` points to a `Store` buffer
and `justified`, `finalized` point to 40-byte `Checkpoint` buffers.
-/
namespace Lantern.Reference.UpdateUnrealizedCheckpoints

open Lantern.Reference
open Lantern.Contract
open Lantern.Models

/-- `Store` and `Checkpoint` byte offsets and sizes (`include/lantern.inc`). -/
def STORE_UNREALIZED_JUSTIFIED_CHECKPOINT : Nat := 104
def STORE_UNREALIZED_FINALIZED_CHECKPOINT : Nat := 144
def CHECKPOINT_EPOCH : Nat := 0
def CHECKPOINT_ROOT : Nat := 8
def CHECKPOINT_BYTES : Nat := 40
def STORE_CONFIG : Nat := 296
def CONFIG_SIZE : Nat := 1928
def STORE_FIXED : Nat := STORE_CONFIG + CONFIG_SIZE

/-- ABI arguments for `lantern_update_unrealized_checkpoints(store, justified, finalized)`. -/
structure Args where
  store : Nat
  justified : Nat
  finalized : Nat
  deriving DecidableEq, Repr

/-- Pointer arguments in core ABI order (`store`, `justified`, `finalized`). -/
def argsList (a : Args) : List Nat := [a.store, a.justified, a.finalized]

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

/-- Decode a 40-byte `Checkpoint` (`epoch` u64 at +0, `root` 32 bytes at +8) from memory. -/
def checkpointAt (m : Memory) (base : Nat) : EthLib.Consensus.Checkpoint where
  epoch := UInt64.ofNat (u64At m (base + CHECKPOINT_EPOCH))
  root := Vector.ofFn fun i : Fin 32 => byteAt m (base + CHECKPOINT_ROOT + i.val)

/-- Construct an `EthLib.Consensus.Store` carrying `unrealizedJustifiedCheckpoint`
and `unrealizedFinalizedCheckpoint` from memory. -/
def storeAt (m : Memory) (a : Args) : EthLib.Consensus.Store .mainnet .phase0 where
  timeMs := 0
  genesisTimeMs := 0
  justifiedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  finalizedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  unrealizedJustifiedCheckpoint := checkpointAt m (a.store + STORE_UNREALIZED_JUSTIFIED_CHECKPOINT)
  unrealizedFinalizedCheckpoint := checkpointAt m (a.store + STORE_UNREALIZED_FINALIZED_CHECKPOINT)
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

/-- EthLib reference output store for `lantern_update_unrealized_checkpoints`. -/
def expectedStore (m : Memory) (a : Args) : EthLib.Consensus.Store .mainnet .phase0 :=
  EthLib.Consensus.Store.updateUnrealizedCheckpoints
    (storeAt m a) (checkpointAt m a.justified) (checkpointAt m a.finalized)

/-- Memory at `[base, base + 40)` represents `cp : EthLib.Consensus.Checkpoint`. -/
def HoldsCheckpoint (m : Memory) (base : Nat) (cp : EthLib.Consensus.Checkpoint) : Prop :=
  u64At m (base + CHECKPOINT_EPOCH) = cp.epoch.toNat ∧
  ∀ i : Fin 32, byteAt m (base + CHECKPOINT_ROOT + i.val) = cp.root[i]

theorem holdsCheckpoint_checkpointAt (m : Memory) (base : Nat) :
    HoldsCheckpoint m base (checkpointAt m base) := by
  refine ⟨?_, fun i => ?_⟩
  · simp [checkpointAt, UInt64.toNat_ofNat_of_lt' (u64At_lt m _)]
  · simp [checkpointAt]

theorem expectedStore_unrealizedJustifiedCheckpoint (m : Memory) (a : Args) :
    (expectedStore m a).unrealizedJustifiedCheckpoint =
      if u64At m (a.store + STORE_UNREALIZED_JUSTIFIED_CHECKPOINT) < u64At m a.justified then
        checkpointAt m a.justified
      else
        checkpointAt m (a.store + STORE_UNREALIZED_JUSTIFIED_CHECKPOINT) := by
  unfold expectedStore EthLib.Consensus.Store.updateUnrealizedCheckpoints
  have hcur : (storeAt m a).unrealizedJustifiedCheckpoint.epoch.toNat =
      u64At m (a.store + STORE_UNREALIZED_JUSTIFIED_CHECKPOINT) := by
    simp [storeAt, checkpointAt, CHECKPOINT_EPOCH, UInt64.toNat_ofNat_of_lt' (u64At_lt m _)]
  have hjus : (checkpointAt m a.justified).epoch.toNat = u64At m a.justified := by
    simp [checkpointAt, CHECKPOINT_EPOCH, UInt64.toNat_ofNat_of_lt' (u64At_lt m _)]
  have hlt : ((storeAt m a).unrealizedJustifiedCheckpoint.epoch < (checkpointAt m a.justified).epoch) ↔
      u64At m (a.store + STORE_UNREALIZED_JUSTIFIED_CHECKPOINT) < u64At m a.justified := by
    change (storeAt m a).unrealizedJustifiedCheckpoint.epoch.toNat <
      (checkpointAt m a.justified).epoch.toNat ↔ _
    rw [hcur, hjus]
  by_cases h1 : u64At m (a.store + STORE_UNREALIZED_JUSTIFIED_CHECKPOINT) < u64At m a.justified
  · have h1p : (storeAt m a).unrealizedJustifiedCheckpoint.epoch < (checkpointAt m a.justified).epoch :=
      hlt.mpr h1
    simp only [h1, h1p, ↓reduceIte]
    split <;> rfl
  · have h1p : ¬((storeAt m a).unrealizedJustifiedCheckpoint.epoch < (checkpointAt m a.justified).epoch) :=
      mt hlt.mp h1
    simp only [h1, h1p, ↓reduceIte]
    split <;> rfl

theorem expectedStore_unrealizedFinalizedCheckpoint (m : Memory) (a : Args) :
    (expectedStore m a).unrealizedFinalizedCheckpoint =
      if u64At m (a.store + STORE_UNREALIZED_FINALIZED_CHECKPOINT) < u64At m a.finalized then
        checkpointAt m a.finalized
      else
        checkpointAt m (a.store + STORE_UNREALIZED_FINALIZED_CHECKPOINT) := by
  unfold expectedStore EthLib.Consensus.Store.updateUnrealizedCheckpoints
  have hcur : (storeAt m a).unrealizedFinalizedCheckpoint.epoch.toNat =
      u64At m (a.store + STORE_UNREALIZED_FINALIZED_CHECKPOINT) := by
    simp [storeAt, checkpointAt, CHECKPOINT_EPOCH, UInt64.toNat_ofNat_of_lt' (u64At_lt m _)]
  have hfin : (checkpointAt m a.finalized).epoch.toNat = u64At m a.finalized := by
    simp [checkpointAt, CHECKPOINT_EPOCH, UInt64.toNat_ofNat_of_lt' (u64At_lt m _)]
  have hlt : ((storeAt m a).unrealizedFinalizedCheckpoint.epoch < (checkpointAt m a.finalized).epoch) ↔
      u64At m (a.store + STORE_UNREALIZED_FINALIZED_CHECKPOINT) < u64At m a.finalized := by
    change (storeAt m a).unrealizedFinalizedCheckpoint.epoch.toNat <
      (checkpointAt m a.finalized).epoch.toNat ↔ _
    rw [hcur, hfin]
  by_cases h1 : (storeAt m a).unrealizedJustifiedCheckpoint.epoch < (checkpointAt m a.justified).epoch <;>
    by_cases h2 : u64At m (a.store + STORE_UNREALIZED_FINALIZED_CHECKPOINT) < u64At m a.finalized
  · have h2p : (storeAt m a).unrealizedFinalizedCheckpoint.epoch < (checkpointAt m a.finalized).epoch :=
      hlt.mpr h2
    simp only [h1, h2, h2p, ↓reduceIte]
  · have h2p : ¬((storeAt m a).unrealizedFinalizedCheckpoint.epoch < (checkpointAt m a.finalized).epoch) :=
      mt hlt.mp h2
    simp only [h1, h2, h2p, ↓reduceIte]
    rfl
  · have h2p : (storeAt m a).unrealizedFinalizedCheckpoint.epoch < (checkpointAt m a.finalized).epoch :=
      hlt.mpr h2
    simp only [h1, h2, h2p, ↓reduceIte]
  · have h2p : ¬((storeAt m a).unrealizedFinalizedCheckpoint.epoch < (checkpointAt m a.finalized).epoch) :=
      mt hlt.mp h2
    simp only [h1, h2, h2p, ↓reduceIte]
    rfl

/-- Caller must:
- `store` is an 8-byte aligned, non-wrapping `Store` buffer (`STORE_FIXED = 2224` bytes).
- `justified` is an 8-byte aligned, non-wrapping 40-byte `Checkpoint` buffer.
- `finalized` is an 8-byte aligned, non-wrapping 40-byte `Checkpoint` buffer.
- `store` is byte-disjoint from `justified` and `finalized`. -/
def entry (_m : Memory) (a : Args) : Prop :=
  a.store % 8 = 0 ∧ Fits a.store STORE_FIXED ∧
  a.justified % 8 = 0 ∧ Fits a.justified CHECKPOINT_BYTES ∧
  a.finalized % 8 = 0 ∧ Fits a.finalized CHECKPOINT_BYTES ∧
  Apart a.store STORE_FIXED a.justified CHECKPOINT_BYTES ∧
  Apart a.store STORE_FIXED a.finalized CHECKPOINT_BYTES

/-- Declared readable footprint: the store's two unrealized checkpoints (`+104..+184`)
and the 40-byte `justified` and `finalized` input checkpoints. -/
def readable (_m : Memory) (a : Args) (p : Address) : Prop :=
  Within (a.store + STORE_UNREALIZED_JUSTIFIED_CHECKPOINT) (2 * CHECKPOINT_BYTES) p ∨
  Within a.justified CHECKPOINT_BYTES p ∨ Within a.finalized CHECKPOINT_BYTES p

/-- Declared writable footprint: the 80 bytes holding `unrealized_justified_checkpoint`
(`+104..+144`) and `unrealized_finalized_checkpoint` (`+144..+184`) in `store`. -/
def writable (_m : Memory) (a : Args) (p : Address) : Prop :=
  Within (a.store + STORE_UNREALIZED_JUSTIFIED_CHECKPOINT) (2 * CHECKPOINT_BYTES) p

/-- Reference behaviour: updates `store.unrealized_justified_checkpoint` and
`store.unrealized_finalized_checkpoint` to match
`EthLib.Consensus.Store.updateUnrealizedCheckpoints`.
Void ABI leaves `status` unconstrained. -/
def result (m : Memory) (a : Args) (_status : Nat) (m' : Memory) : Prop :=
  let s' := expectedStore m a
  HoldsCheckpoint m' (a.store + STORE_UNREALIZED_JUSTIFIED_CHECKPOINT) s'.unrealizedJustifiedCheckpoint ∧
  HoldsCheckpoint m' (a.store + STORE_UNREALIZED_FINALIZED_CHECKPOINT) s'.unrealizedFinalizedCheckpoint

/-- Function contract for `lantern_update_unrealized_checkpoints` (`ARCHITECTURE.md` section 8). -/
def spec : Spec Args where
  name := "lantern_update_unrealized_checkpoints"
  entry := entry
  readable := readable
  writable := writable
  state := fun _ _ _ => False
  resourceFootprint := fun _ _ _ => False
  result := result
  sufficient := fun _ _ => True
  secret := fun _ _ _ => False
  callees := []
  effects := fun _ _ _ effs => effs = []
  stackBound
    | .x86_64, _, _ => 8
    | .arm64, _, _ => 0
    | .riscv64, _, _ => 0

end Lantern.Reference.UpdateUnrealizedCheckpoints
