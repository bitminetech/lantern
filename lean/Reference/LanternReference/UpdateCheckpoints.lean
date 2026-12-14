import EthLib.Consensus.ForkChoice.Handlers
import LanternReference.Common

/-!
EthLib-backed reference and ISA-independent `Lantern.Contract.Spec` for
`lantern_update_checkpoints` (`docs/reference/fork-choice.md`, `Role: L1`,
`ARCHITECTURE.md` sections 3, 6, 8).

Updates `store.justified_checkpoint` to `justified` when `store.justified_checkpoint.epoch < justified.epoch`,
and `store.finalized_checkpoint` to `finalized` when `store.finalized_checkpoint.epoch < finalized.epoch`,
matching `EthLib.Consensus.Store.updateCheckpoints`.
Void return ABI (`rax`/`x0`/`a0` not zeroed; status unconstrained in `Spec.result`,
`Spec.state := fun _ _ _ => False`).
-/
namespace Lantern.Reference.UpdateCheckpoints

open Lantern.Reference
open Lantern.Contract
open Lantern.Models

/-- Field byte offsets and sizes (`include/lantern.inc`, `include/types.inc`). -/
def STORE_JUSTIFIED_CHECKPOINT_OFFSET : Nat := 24
def STORE_FINALIZED_CHECKPOINT_OFFSET : Nat := 64
def CHECKPOINT_EPOCH_OFFSET : Nat := 0
def CHECKPOINT_ROOT_OFFSET : Nat := 8
def CHECKPOINT_BYTES : Nat := 40
def STORE_CONFIG_OFFSET : Nat := 296
def CONFIG_SIZE : Nat := 1928
def STORE_FIXED : Nat := STORE_CONFIG_OFFSET + CONFIG_SIZE

/-- ABI arguments for `lantern_update_checkpoints(store, justified, finalized)`. -/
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

private theorem readLE_inj (m m' : Memory) (a b : Nat) :
    ∀ w, readLE m' a w = readLE m b w → ∀ i < w, m' (addr (a + i)) = m (addr (b + i))
  | 0, _, _, hi => by omega
  | w + 1, heq, i, hi => by
    have ih := readLE_inj m m' (a + 1) (b + 1) w
    have hb1 : (byteAt m' a).toNat < 256 := (byteAt m' a).toBitVec.isLt
    have hb2 : (byteAt m b).toNat < 256 := (byteAt m b).toBitVec.isLt
    simp only [readLE] at heq
    have hhead : (byteAt m' a).toNat = (byteAt m b).toNat := by omega
    have htail : readLE m' (a + 1) w = readLE m (b + 1) w := by omega
    cases i with
    | zero =>
      simp only [Nat.add_zero]
      exact congrArg UInt8.toBitVec (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hhead))
    | succ j =>
      have hj := ih htail j (by omega)
      rwa [show a + (j + 1) = (a + 1) + j by omega, show b + (j + 1) = (b + 1) + j by omega]

private theorem readLE_congr (m m' : Memory) (a b : Nat) :
    ∀ w, (∀ i < w, m' (addr (a + i)) = m (addr (b + i))) → readLE m' a w = readLE m b w
  | 0, _ => rfl
  | w + 1, h => by
    have h0 : m' (addr a) = m (addr b) := by simpa using h 0 (by omega)
    have hb : byteAt m' a = byteAt m b := UInt8.eq_of_toBitVec_eq h0
    have htail : readLE m' (a + 1) w = readLE m (b + 1) w :=
      readLE_congr m m' (a + 1) (b + 1) w fun i hi => by
        have hi' := h (i + 1) (by omega)
        rwa [show a + (i + 1) = (a + 1) + i by omega,
             show b + (i + 1) = (b + 1) + i by omega] at hi'
    simp [readLE, hb, htail]

/-- Read a 40-byte `Checkpoint` (`epoch : u64`, `root : Bytes32`) from memory `m` at `p`. -/
def checkpointAt (m : Memory) (p : Nat) : EthLib.Consensus.Checkpoint where
  epoch := UInt64.ofNat (u64At m (p + CHECKPOINT_EPOCH_OFFSET))
  root := Vector.ofFn fun i : Fin 32 => byteAt m (p + CHECKPOINT_ROOT_OFFSET + i.val)

private def zeroRoot : EthLib.Consensus.Root := Vector.replicate 32 0
private def zeroCheckpoint : EthLib.Consensus.Checkpoint := ⟨0, zeroRoot⟩

/-- Construct an `EthLib.Consensus.Store` carrying `justifiedCheckpoint` and
`finalizedCheckpoint` from memory at `storePtr`. -/
def storeAt (m : Memory) (storePtr : Nat) :
    EthLib.Consensus.Store EthLib.Consensus.Preset.mainnet .phase0 where
  timeMs := 0
  genesisTimeMs := 0
  justifiedCheckpoint := checkpointAt m (storePtr + STORE_JUSTIFIED_CHECKPOINT_OFFSET)
  finalizedCheckpoint := checkpointAt m (storePtr + STORE_FINALIZED_CHECKPOINT_OFFSET)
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

/-- Expected post-call `Store` via `EthLib.Consensus.Store.updateCheckpoints`. -/
def expectedStore (m : Memory) (a : Args) :
    EthLib.Consensus.Store EthLib.Consensus.Preset.mainnet .phase0 :=
  (storeAt m a.store).updateCheckpoints
    (checkpointAt m a.justified) (checkpointAt m a.finalized)

/-- Memory at `p` holds `EthLib.Consensus.Checkpoint` `cp` (`epoch` + `root`). -/
def HoldsCheckpoint (m : Memory) (p : Nat) (cp : EthLib.Consensus.Checkpoint) : Prop :=
  HoldsU64 m (p + CHECKPOINT_EPOCH_OFFSET) cp.epoch.toNat ∧
  ∀ i : Fin 32, byteAt m (p + CHECKPOINT_ROOT_OFFSET + i.val) = cp.root[i.val]

theorem holdsCheckpoint_checkpointAt_iff (m m' : Memory) (dst src : Nat) :
    HoldsCheckpoint m' dst (checkpointAt m src) ↔
      ∀ i < CHECKPOINT_BYTES, m' (addr (dst + i)) = m (addr (src + i)) := by
  have hlt : u64At m (src + CHECKPOINT_EPOCH_OFFSET) < 2 ^ 64 := u64At_lt m _
  have hepoch : (checkpointAt m src).epoch.toNat = u64At m src := by
    simp only [checkpointAt, CHECKPOINT_EPOCH_OFFSET, Nat.add_zero]
    exact UInt64.toNat_ofNat_of_lt' (by simpa [CHECKPOINT_EPOCH_OFFSET] using hlt)
  constructor
  · rintro ⟨⟨_, hu⟩, hroot⟩ i hi
    by_cases hi8 : i < 8
    · simp only [CHECKPOINT_EPOCH_OFFSET, Nat.add_zero] at hu
      rw [hepoch] at hu
      exact readLE_inj m m' dst src 8 hu i hi8
    · have hi32 : i - 8 < 32 := by unfold CHECKPOINT_BYTES at hi; omega
      have hb := hroot ⟨i - 8, hi32⟩
      simp only [checkpointAt, CHECKPOINT_ROOT_OFFSET, Vector.getElem_ofFn] at hb
      have hsub : dst + 8 + (i - 8) = dst + i := by omega
      have hsub2 : src + 8 + (i - 8) = src + i := by omega
      rw [hsub, hsub2] at hb
      exact congrArg UInt8.toBitVec hb
  · intro h
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [hepoch]; exact u64At_lt m src
    · simp only [CHECKPOINT_EPOCH_OFFSET, Nat.add_zero]
      rw [hepoch]
      exact readLE_congr m m' dst src 8 fun i hi => h i (by unfold CHECKPOINT_BYTES; omega)
    · intro i
      simp only [checkpointAt, CHECKPOINT_ROOT_OFFSET, Vector.getElem_ofFn]
      have hi := h (8 + i.val) (by unfold CHECKPOINT_BYTES; omega)
      rw [← Nat.add_assoc, ← Nat.add_assoc] at hi
      exact UInt8.eq_of_toBitVec_eq hi

theorem expectedStore_justifiedCheckpoint (m : Memory) (a : Args) :
    (expectedStore m a).justifiedCheckpoint =
      if u64At m (a.store + STORE_JUSTIFIED_CHECKPOINT_OFFSET) < u64At m a.justified then
        checkpointAt m a.justified
      else
        checkpointAt m (a.store + STORE_JUSTIFIED_CHECKPOINT_OFFSET) := by
  have hlt1 : u64At m (a.store + STORE_JUSTIFIED_CHECKPOINT_OFFSET) < 2 ^ 64 := u64At_lt m _
  have hlt2 : u64At m a.justified < 2 ^ 64 := u64At_lt m _
  have hlt_iff :
      ((storeAt m a.store).justifiedCheckpoint.epoch < (checkpointAt m a.justified).epoch) ↔
        u64At m (a.store + STORE_JUSTIFIED_CHECKPOINT_OFFSET) < u64At m a.justified := by
    simp only [storeAt, checkpointAt, CHECKPOINT_EPOCH_OFFSET, Nat.add_zero,
      UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat_of_lt' hlt1, UInt64.toNat_ofNat_of_lt' hlt2]
  unfold expectedStore EthLib.Consensus.Store.updateCheckpoints
  by_cases h : u64At m (a.store + STORE_JUSTIFIED_CHECKPOINT_OFFSET) < u64At m a.justified
  · have h' : (storeAt m a.store).justifiedCheckpoint.epoch < (checkpointAt m a.justified).epoch :=
      hlt_iff.mpr h
    simp only [h, h', ↓reduceIte]
    split <;> rfl
  · have h' : ¬((storeAt m a.store).justifiedCheckpoint.epoch < (checkpointAt m a.justified).epoch) :=
      fun hc => h (hlt_iff.mp hc)
    simp only [h, h', ↓reduceIte]
    split <;> rfl

theorem expectedStore_finalizedCheckpoint (m : Memory) (a : Args) :
    (expectedStore m a).finalizedCheckpoint =
      if u64At m (a.store + STORE_FINALIZED_CHECKPOINT_OFFSET) < u64At m a.finalized then
        checkpointAt m a.finalized
      else
        checkpointAt m (a.store + STORE_FINALIZED_CHECKPOINT_OFFSET) := by
  have hlt1 : u64At m (a.store + STORE_FINALIZED_CHECKPOINT_OFFSET) < 2 ^ 64 := u64At_lt m _
  have hlt2 : u64At m a.finalized < 2 ^ 64 := u64At_lt m _
  have hlt_iff :
      ((storeAt m a.store).finalizedCheckpoint.epoch < (checkpointAt m a.finalized).epoch) ↔
        u64At m (a.store + STORE_FINALIZED_CHECKPOINT_OFFSET) < u64At m a.finalized := by
    simp only [storeAt, checkpointAt, CHECKPOINT_EPOCH_OFFSET, Nat.add_zero,
      UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat_of_lt' hlt1, UInt64.toNat_ofNat_of_lt' hlt2]
  unfold expectedStore EthLib.Consensus.Store.updateCheckpoints
  have hfin :
      (if (storeAt m a.store).justifiedCheckpoint.epoch < (checkpointAt m a.justified).epoch then
        { storeAt m a.store with justifiedCheckpoint := checkpointAt m a.justified }
      else storeAt m a.store).finalizedCheckpoint = (storeAt m a.store).finalizedCheckpoint := by
    split <;> rfl
  by_cases h : u64At m (a.store + STORE_FINALIZED_CHECKPOINT_OFFSET) < u64At m a.finalized
  · have h' : (storeAt m a.store).finalizedCheckpoint.epoch < (checkpointAt m a.finalized).epoch :=
      hlt_iff.mpr h
    simp only [hfin, h, h', ↓reduceIte]
  · have h' : ¬((storeAt m a.store).finalizedCheckpoint.epoch < (checkpointAt m a.finalized).epoch) :=
      fun hc => h (hlt_iff.mp hc)
    simp only [hfin, h, h', ↓reduceIte]
    rfl

/-- Caller must:
- `store` is an 8-byte aligned, non-wrapping `STORE_FIXED`-byte `Store` buffer.
- `justified` is an 8-byte aligned, non-wrapping 40-byte `Checkpoint` buffer.
- `finalized` is an 8-byte aligned, non-wrapping 40-byte `Checkpoint` buffer.
- Neither `justified` nor `finalized` overlaps `store`'s `[24, 104)` checkpoint fields. -/
def entry (_m : Memory) (a : Args) : Prop :=
  a.store % 8 = 0 ∧ Fits a.store STORE_FIXED ∧
  a.justified % 8 = 0 ∧ Fits a.justified CHECKPOINT_BYTES ∧
  a.finalized % 8 = 0 ∧ Fits a.finalized CHECKPOINT_BYTES ∧
  Apart (a.store + STORE_JUSTIFIED_CHECKPOINT_OFFSET) (2 * CHECKPOINT_BYTES)
    a.justified CHECKPOINT_BYTES ∧
  Apart (a.store + STORE_JUSTIFIED_CHECKPOINT_OFFSET) (2 * CHECKPOINT_BYTES)
    a.finalized CHECKPOINT_BYTES

/-- Declared readable footprint: `store.justified_checkpoint`, `store.finalized_checkpoint`,
`justified`, and `finalized` (40 bytes each). -/
def readable (_m : Memory) (a : Args) (p : Address) : Prop :=
  Within (a.store + STORE_JUSTIFIED_CHECKPOINT_OFFSET) CHECKPOINT_BYTES p ∨
  Within (a.store + STORE_FINALIZED_CHECKPOINT_OFFSET) CHECKPOINT_BYTES p ∨
  Within a.justified CHECKPOINT_BYTES p ∨
  Within a.finalized CHECKPOINT_BYTES p

/-- Declared writable footprint: `store.justified_checkpoint` and `store.finalized_checkpoint`. -/
def writable (_m : Memory) (a : Args) (p : Address) : Prop :=
  Within (a.store + STORE_JUSTIFIED_CHECKPOINT_OFFSET) CHECKPOINT_BYTES p ∨
  Within (a.store + STORE_FINALIZED_CHECKPOINT_OFFSET) CHECKPOINT_BYTES p

/-- Reference behaviour: updates `store.justified_checkpoint` and `store.finalized_checkpoint`
to match `EthLib.Consensus.Store.updateCheckpoints`. Status is unconstrained (`void` return ABI). -/
def result (m : Memory) (a : Args) (_status : Nat) (m' : Memory) : Prop :=
  let expected := expectedStore m a
  HoldsCheckpoint m' (a.store + STORE_JUSTIFIED_CHECKPOINT_OFFSET) expected.justifiedCheckpoint ∧
  HoldsCheckpoint m' (a.store + STORE_FINALIZED_CHECKPOINT_OFFSET) expected.finalizedCheckpoint

/-- Documented stack bound per ISA (`docs/reference/fork-choice.md`). -/
def stackBytes : Isa → Nat
  | .x86_64 => 8
  | .arm64 => 0
  | .riscv64 => 0

/-- ISA-independent contract for `lantern_update_checkpoints` (`ARCHITECTURE.md` section 8). -/
def spec : Spec Args where
  name := "lantern_update_checkpoints"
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
  stackBound isa _ _ := stackBytes isa

end Lantern.Reference.UpdateCheckpoints
