import EthLib.Consensus.Accessors
import LanternReference.Common
import LanternReference.IsActiveValidator

/-!
EthLib-backed reference and ISA-independent `Lantern.Contract.Spec` for
`lantern_get_active_validator_indices` (`docs/reference/helpers.md`,
`EthLib.Consensus.getActiveValidatorIndices`).

Role: L1. Non-leaf function (`phase0..gloas` × `mainnet`/`minimal`) calling
`lantern_is_active_validator`.
Arguments: `(state, epoch, out)` where `state` points to a `BeaconState` buffer,
`epoch` points to an 8-byte `Uint64`, and `out` points to an `IndexList` buffer with
`out.size` initialized to its accessible byte capacity.
- If `out.size < 24 + 8 * state.validators.count`, returns `LANTERN_BUFFER_TOO_SMALL` (`1`).
- Otherwise, writes `out.offset := 24`, `out.count := indices.length`, and each active
  validator index at `out + 24 + 8 * k`, and returns `LANTERN_OK` (`0`).
-/
namespace Lantern.Reference.GetActiveValidatorIndices

open Lantern.Reference
open Lantern.Contract
open Lantern.Models

/-- ABI and preset arguments of `lantern_get_active_validator_indices(state, epoch, out)`. -/
structure Args where
  preset : Preset
  state : Nat
  epoch : Nat
  out : Nat
  deriving DecidableEq, Repr

/-- Pointer arguments in core ABI order (`state`, `epoch`, `out`). -/
def argsList (a : Args) : List Nat := [a.state, a.epoch, a.out]

/-- Map `Lantern.Models.Preset` to `EthLib.Consensus.Preset`. -/
def toEthLibPreset : Preset → EthLib.Consensus.Preset
  | .mainnet => EthLib.Consensus.Preset.mainnet
  | .minimal => EthLib.Consensus.Preset.minimal

/-- Byte offset of `BeaconState.validators` `PartRef` (`BeaconState_validators` in
`include/lantern.inc`), invariant across all 8 forks (`phase0`..`gloas`) and
parameterized by preset. -/
def validatorsOffset : Preset → Nat
  | .mainnet => 0x80128
  | .minimal => 0x1128

/-- Byte offset of `BeaconState.validators.count` (`validatorsOffset + 8`). -/
def validatorsCountOffset (p : Preset) : Nat :=
  validatorsOffset p + 8

/-- Minimum fixed-part byte size of a valid `BeaconState` (`phase0` fixed size,
covering `BeaconState.validators` `PartRef`). -/
def beaconStateMinBytes : Preset → Nat
  | .mainnet => 0x2901e8
  | .minimal => 0x1be8

/-- Size in bytes of one `Validator` record (`Validator__mem` in `include/types.inc`). -/
def validatorMemBytes : Nat := 128

/-- Byte offset of `IndexList.offset` (`LIST_OFFSET` in `include/lantern.inc`). -/
def indexListOffsetOffset : Nat := 8

/-- Byte offset of `IndexList.count` (`LIST_COUNT` in `include/lantern.inc`). -/
def indexListCountOffset : Nat := 16

/-- Byte offset of `IndexList` entries (`LIST_FIXED` in `include/lantern.inc`). -/
def indexListFixedOffset : Nat := 24

/-- Byte offset of the `validators` part within the `BeaconState` buffer. -/
def validatorsPartOffsetAt (p : Preset) (m : Memory) (state : Nat) : Nat :=
  u64At m (state + validatorsOffset p)

/-- Number of validators in `state.validators` (`PartRef.count`). -/
def validatorsCountAt (p : Preset) (m : Memory) (state : Nat) : Nat :=
  u64At m (state + validatorsCountOffset p)

def validatorsPartOffset (m : Memory) (a : Args) : Nat :=
  validatorsPartOffsetAt a.preset m a.state

def validatorsCount (m : Memory) (a : Args) : Nat :=
  validatorsCountAt a.preset m a.state

/-- Address of `state.validators[i]` in memory. -/
def validatorAddrAt (p : Preset) (m : Memory) (state : Nat) (i : Nat) : Nat :=
  state + validatorsPartOffsetAt p m state + validatorMemBytes * i

def validatorAddr (m : Memory) (a : Args) (i : Nat) : Nat :=
  validatorAddrAt a.preset m a.state i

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

/-- Construct an `EthLib.Consensus.BeaconState (toEthLibPreset p) .glamsterdam` from
memory at `state`, populating `validators` from the `validators` `PartRef`. -/
def stateAt (p : Preset) (m : Memory) (state : Nat) :
    EthLib.Consensus.BeaconState (toEthLibPreset p) .glamsterdam where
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
  validators := .ofData
    (Array.ofFn fun i : Fin (validatorsCountAt p m state) =>
      IsActiveValidator.validatorAt m (validatorAddrAt p m state i.val))
    (by rfl)
  balances := ⟨#[], by rfl⟩
  randaoMixes := .ofVector (Vector.replicate _ (Vector.replicate 32 0))
  slashings := .ofVector (Vector.replicate _ 0)
  previousEpochAttestations := fun h => absurd h (by decide)
  currentEpochAttestations := fun h => absurd h (by decide)
  previousEpochParticipation := fun _ => ⟨#[], by rfl⟩
  currentEpochParticipation := fun _ => ⟨#[], by rfl⟩
  justificationBits := ⟨Vector.replicate _ false⟩
  previousJustifiedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  currentJustifiedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  finalizedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  inactivityScores := fun _ => ⟨#[], by rfl⟩
  currentSyncCommittee := fun _ => .of (EthLib.Consensus.SyncCommittee.empty _)
  nextSyncCommittee := fun _ => .of (EthLib.Consensus.SyncCommittee.empty _)
  latestExecutionPayloadHeader := fun h => absurd h (by decide)
  latestBlockHash := fun _ => Vector.replicate 32 0
  nextWithdrawalIndex := fun _ => 0
  nextWithdrawalValidatorIndex := fun _ => 0
  historicalSummaries := fun _ => ⟨#[], by simp⟩
  depositRequestsStartIndex := fun _ => 0
  depositBalanceToConsume := fun _ => 0
  exitBalanceToConsume := fun _ => 0
  earliestExitEpoch := fun _ => 0
  consolidationBalanceToConsume := fun _ => 0
  earliestConsolidationEpoch := fun _ => 0
  pendingDeposits := fun _ => ⟨#[], by rfl⟩
  pendingPartialWithdrawals := fun _ => ⟨#[], by rfl⟩
  pendingConsolidations := fun _ => ⟨#[], by rfl⟩
  proposerLookahead := fun _ => Vector.replicate _ 0
  builders := fun _ => ⟨#[]⟩
  nextWithdrawalBuilderIndex := fun _ => 0
  executionPayloadAvailability := fun _ => ⟨Vector.replicate _ false⟩
  builderPendingPayments := fun _ => .ofVector (Vector.replicate _ EthLib.Consensus.BuilderPendingPayment.empty)
  builderPendingWithdrawals := fun _ => ⟨#[]⟩
  latestExecutionPayloadBid := fun _ =>
    { parentBlockHash := Vector.replicate 32 0
      parentBlockRoot := Vector.replicate 32 0
      blockHash := Vector.replicate 32 0
      prevRandao := Vector.replicate 32 0
      feeRecipient := Vector.replicate 20 0
      gasLimit := 0
      builderIndex := 0
      slot := 0
      value := 0
      executionPayment := 0
      blobKzgCommitments := ⟨#[], by cases p <;> decide⟩
      executionRequestsRoot := Vector.replicate 32 0
      inclusionListBits := fun h => absurd h (by decide) }
  payloadExpectedWithdrawals := fun _ => ⟨#[], by cases p <;> decide⟩
  ptcWindow := fun _ => .ofVector (Vector.replicate _ (Vector.replicate _ 0))

private theorem stateAt_validators (p : Preset) (m : Memory) (state : Nat) :
    (stateAt p m state).validators.data =
      Array.ofFn (fun i : Fin (validatorsCountAt p m state) =>
        IsActiveValidator.validatorAt m (validatorAddrAt p m state i.val)) :=
  rfl

/-- EthLib reference list of active validator indices. -/
@[irreducible] def ref (p : Preset) (m : Memory) (state epoch : Nat) :
    List EthLib.Consensus.ValidatorIndex :=
  EthLib.Consensus.getActiveValidatorIndices
    (stateAt p m state) (IsActiveValidator.epochAt m epoch)

/-- The accessor depends only on the decoded registry, and the same adapter applies to
every EthLib fork whose registry equals the ABI registry. -/
theorem ref_eq_from_registry (p : Preset) (m : Memory) (state epoch : Nat)
    {fork} (decoded : EthLib.Consensus.BeaconState (toEthLibPreset p) fork)
    (hRegistry : decoded.validators.data =
      (stateAt p m state).validators.data) :
    EthLib.Consensus.getActiveValidatorIndices decoded (IsActiveValidator.epochAt m epoch) =
      ref p m state epoch := by
  unfold ref EthLib.Consensus.getActiveValidatorIndices
  rw [hRegistry]

/-- Whether validator `i` is active at `epoch`. -/
def isValidatorActive (p : Preset) (m : Memory) (state epoch i : Nat) : Bool :=
  IsActiveValidator.activeBool m ⟨validatorAddrAt p m state i, epoch, 0⟩

/-- Recursive active-index collector matching the assembly loop over `rem` validators
starting at index `idx`. -/
def collectActive (p : Preset) (m : Memory) (state epoch : Nat) : Nat → Nat → List Nat
  | _, 0 => []
  | idx, rem + 1 =>
    if isValidatorActive p m state epoch idx then
      idx :: collectActive p m state epoch (idx + 1) rem
    else
      collectActive p m state epoch (idx + 1) rem

private theorem filterMap_zipIdx_ofFn_shift (p : Preset) (m : Memory) (state epoch : Nat) :
    ∀ n start,
      ((List.ofFn fun i : Fin n =>
          IsActiveValidator.validatorAt m (validatorAddrAt p m state (start + i.val))).zipIdx start).filterMap
        (fun x =>
          if EthLib.Consensus.isActiveValidator x.1 (IsActiveValidator.epochAt m epoch) then
            some x.2.toUInt64
          else none) =
      (collectActive p m state epoch start n).map Nat.toUInt64
  | 0, _ => by simp [collectActive]
  | n + 1, start => by
    rw [List.ofFn_succ, List.zipIdx_cons, List.filterMap_cons]
    have htail :
        ((List.ofFn fun i : Fin n =>
            IsActiveValidator.validatorAt m (validatorAddrAt p m state (start + i.succ.val))).zipIdx
          (start + 1)).filterMap
          (fun x =>
            if EthLib.Consensus.isActiveValidator x.1 (IsActiveValidator.epochAt m epoch) then
              some x.2.toUInt64
            else none) =
        (collectActive p m state epoch (start + 1) n).map Nat.toUInt64 := by
      have hfn :
          (fun i : Fin n =>
            IsActiveValidator.validatorAt m (validatorAddrAt p m state (start + i.succ.val))) =
          (fun i : Fin n =>
            IsActiveValidator.validatorAt m (validatorAddrAt p m state ((start + 1) + i.val))) := by
        funext i
        rw [Fin.val_succ]
        rw [show start + (i.val + 1) = (start + 1) + i.val by omega]
      rw [hfn]
      exact filterMap_zipIdx_ofFn_shift p m state epoch n (start + 1)
    rw [htail]
    simp only [Fin.val_zero, Nat.add_zero, collectActive, isValidatorActive,
      IsActiveValidator.activeBool]
    by_cases ha : EthLib.Consensus.isActiveValidator
        (IsActiveValidator.validatorAt m (validatorAddrAt p m state start))
        (IsActiveValidator.epochAt m epoch)
    · simp only [ha, ↓reduceIte, List.map_cons]
    · simp only [ha, Bool.false_eq_true, ↓reduceIte]

theorem collectActive_map_eq_ref (p : Preset) (m : Memory) (state epoch : Nat) :
    (collectActive p m state epoch 0 (validatorsCountAt p m state)).map Nat.toUInt64 =
      ref p m state epoch := by
  unfold ref EthLib.Consensus.getActiveValidatorIndices
  rw [stateAt_validators, Array.toList_ofFn]
  have h := filterMap_zipIdx_ofFn_shift p m state epoch (validatorsCountAt p m state) 0
  simp only [Nat.zero_add] at h
  exact h.symm

theorem collectActive_length_le (p : Preset) (m : Memory) (state epoch : Nat) :
    ∀ idx rem, (collectActive p m state epoch idx rem).length ≤ rem
  | _, 0 => by simp [collectActive]
  | idx, rem + 1 => by
    simp only [collectActive]
    have ih := collectActive_length_le p m state epoch (idx + 1) rem
    split <;> simp <;> omega

theorem collectActive_mem_bounds (p : Preset) (m : Memory) (state epoch : Nat) :
    ∀ idx rem x, x ∈ collectActive p m state epoch idx rem → idx ≤ x ∧ x < idx + rem
  | _, 0, _, hx => by simp [collectActive] at hx
  | idx, rem + 1, x, hx => by
    simp only [collectActive] at hx
    split at hx
    · simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · omega
      · have h := collectActive_mem_bounds p m state epoch (idx + 1) rem x hx
        omega
    · have h := collectActive_mem_bounds p m state epoch (idx + 1) rem x hx
      omega

theorem collectActive_ordered (p : Preset) (m : Memory) (state epoch : Nat) :
    ∀ idx rem, List.Pairwise (· < ·) (collectActive p m state epoch idx rem)
  | _, 0 => by simp [collectActive]
  | idx, rem + 1 => by
    have htail := collectActive_ordered p m state epoch (idx + 1) rem
    unfold collectActive
    split
    · refine List.pairwise_cons.mpr ⟨?_, htail⟩
      intro x hx
      have hxBound := collectActive_mem_bounds p m state epoch (idx + 1) rem x hx
      omega
    · exact htail

theorem collectActive_membership (p : Preset) (m : Memory) (state epoch : Nat) :
    ∀ idx rem i, i ∈ collectActive p m state epoch idx rem ↔
      idx ≤ i ∧ i < idx + rem ∧ isValidatorActive p m state epoch i = true
  | _, 0, _ => by
    simp only [collectActive, List.not_mem_nil, Nat.add_zero, false_iff]
    rintro ⟨hlo, hhi, _⟩
    omega
  | idx, rem + 1, i => by
    have ht := collectActive_membership p m state epoch (idx + 1) rem i
    have tailForward (h : i ∈ collectActive p m state epoch (idx + 1) rem) :
        idx ≤ i ∧ i < idx + (rem + 1) ∧ isValidatorActive p m state epoch i = true := by
      obtain ⟨hlo, hhi, hactive⟩ := ht.mp h
      exact ⟨by omega, by omega, hactive⟩
    have tailBackward (hne : i ≠ idx) (hlo : idx ≤ i) (hhi : i < idx + (rem + 1))
        (ha : isValidatorActive p m state epoch i = true) :
        i ∈ collectActive p m state epoch (idx + 1) rem :=
      ht.mpr ⟨by omega, by omega, ha⟩
    unfold collectActive
    split
    · rename_i hhead
      constructor
      · intro h
        rcases List.mem_cons.mp h with rfl | h
        · exact ⟨Nat.le_refl _, by omega, hhead⟩
        · exact tailForward h
      · rintro ⟨hlo, hhi, ha⟩
        apply List.mem_cons.mpr
        by_cases he : i = idx
        · exact Or.inl he
        · exact Or.inr (tailBackward he hlo hhi ha)
    · rename_i hhead
      refine ⟨tailForward, ?_⟩
      rintro ⟨hlo, hhi, ha⟩
      apply tailBackward _ hlo hhi ha
      rintro rfl
      exact hhead ha

theorem ref_length_le (p : Preset) (m : Memory) (state epoch : Nat) :
    (ref p m state epoch).length ≤ validatorsCountAt p m state := by
  rw [← collectActive_map_eq_ref, List.length_map]
  exact collectActive_length_le p m state epoch 0 (validatorsCountAt p m state)

theorem collectActive_add (p : Preset) (m : Memory) (state epoch : Nat) :
    ∀ start a b,
      collectActive p m state epoch start (a + b) =
        collectActive p m state epoch start a ++
          collectActive p m state epoch (start + a) b
  | start, 0, b => by simp [collectActive]
  | start, a + 1, b => by
    rw [show a + 1 + b = (a + b) + 1 by omega]
    simp only [collectActive]
    have ih := collectActive_add p m state epoch (start + 1) a b
    rw [show start + (a + 1) = start + 1 + a by omega]
    split
    · simp only [List.cons_append, ih]
    · exact ih

theorem collectActive_succ (p : Preset) (m : Memory) (state epoch idx : Nat) :
    collectActive p m state epoch 0 (idx + 1) =
      collectActive p m state epoch 0 idx ++
        if isValidatorActive p m state epoch idx then [idx] else [] := by
  simpa [collectActive] using collectActive_add p m state epoch 0 idx 1

theorem ref_length_eq_collectActive (p : Preset) (m : Memory) (state epoch : Nat) :
    (ref p m state epoch).length =
      (collectActive p m state epoch 0 (validatorsCountAt p m state)).length := by
  rw [← collectActive_map_eq_ref, List.length_map]

theorem ref_toNat_eq_collectActive (p : Preset) (m : Memory) (state epoch : Nat) :
    (ref p m state epoch).map UInt64.toNat =
      collectActive p m state epoch 0 (validatorsCountAt p m state) := by
  rw [← collectActive_map_eq_ref, List.map_map]
  have hcnt : validatorsCountAt p m state < 2 ^ 64 := u64At_lt m _
  have hmem : ∀ x ∈ collectActive p m state epoch 0 (validatorsCountAt p m state), x < 2 ^ 64 := by
    intro x hx
    have hbd := collectActive_mem_bounds p m state epoch 0 (validatorsCountAt p m state) x hx
    omega
  calc
    (collectActive p m state epoch 0 (validatorsCountAt p m state)).map (UInt64.toNat ∘ Nat.toUInt64)
        = (collectActive p m state epoch 0 (validatorsCountAt p m state)).map id := by
          apply List.map_congr_left
          intro x hx
          have hxlt := hmem x hx
          simp [Function.comp, Nat.toUInt64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hxlt]
    _ = collectActive p m state epoch 0 (validatorsCountAt p m state) := List.map_id _

theorem ref_indices_ordered (p : Preset) (m : Memory) (state epoch : Nat) :
    List.Pairwise (· < ·) ((ref p m state epoch).map UInt64.toNat) := by
  rw [ref_toNat_eq_collectActive]
  exact collectActive_ordered p m state epoch 0 (validatorsCountAt p m state)

theorem ref_indices_membership (p : Preset) (m : Memory) (state epoch i : Nat) :
    i ∈ (ref p m state epoch).map UInt64.toNat ↔
      i < validatorsCountAt p m state ∧ isValidatorActive p m state epoch i = true := by
  rw [ref_toNat_eq_collectActive, collectActive_membership]
  simp only [Nat.zero_le, true_and, Nat.zero_add]

/-- Caller must:
- `state` is an 8-byte aligned, non-wrapping `BeaconState` buffer covering its fixed part
  (`beaconStateMinBytes a.preset`: `0x2901e8` mainnet, `0x1be8` minimal).
- `state.validators` `PartRef` points to an 8-byte aligned, non-wrapping `Validator` array
  (`128` bytes per entry) after the fixed part.
- `epoch` is an 8-byte aligned, non-wrapping 8-byte `Uint64` buffer.
- `out` is an 8-byte aligned, non-wrapping `IndexList` buffer with a valid 8-byte `size`
  header (`8 ≤ listSize m a.out`) describing its accessible extent.
- `out` is byte-disjoint from `state`'s fixed part, `state.validators` array, and `epoch`. -/
def entryFootprint (m : Memory) (a : Args) : Prop :=
  a.state % 8 = 0 ∧ Fits a.state (beaconStateMinBytes a.preset) ∧
  validatorsPartOffset m a % 8 = 0 ∧
  beaconStateMinBytes a.preset ≤ validatorsPartOffset m a ∧
  Fits (a.state + validatorsPartOffset m a) (validatorMemBytes * validatorsCount m a) ∧
  a.epoch % 8 = 0 ∧ Fits a.epoch 8 ∧
  a.out % 8 = 0 ∧ 8 ≤ listSize m a.out ∧ Fits a.out (listSize m a.out) ∧
  Apart a.out (listSize m a.out) a.state (beaconStateMinBytes a.preset) ∧
  Apart a.out (listSize m a.out) (a.state + validatorsPartOffset m a)
    (validatorMemBytes * validatorsCount m a) ∧
  Apart a.out (listSize m a.out) a.epoch 8

/-- The complete borrowed state extent, validated by the caller against its allocation. -/
def stateExtent (m : Memory) (a : Args) : Nat :=
  u64At m a.state

/-- The registry is contained in the complete state input, and the writable output
cannot alias any part of that input, including fields the routine does not read. -/
def entry (m : Memory) (a : Args) : Prop :=
  entryFootprint m a ∧
  Fits a.state (stateExtent m a) ∧
  validatorsPartOffset m a + validatorMemBytes * validatorsCount m a ≤ stateExtent m a ∧
  Apart a.out (listSize m a.out) a.state (stateExtent m a)

/-- The call's stack is disjoint from all bytes of the borrowed state input. -/
def StackApartState (stack : Address → Prop) (m : Memory) (a : Args) : Prop :=
  ∀ p, stack p → ¬Within a.state (stateExtent m a) p

theorem entry_out_apart_state {m : Memory} {a : Args} (h : entry m a) {p : Address}
    (hs : Within a.state (stateExtent m a) p) :
    ¬Within a.out (listSize m a.out) p := by
  intro ho
  rcases h.2.2.2 with h | h <;> unfold Within at hs ho <;> omega

/-- Declared readable footprint: `state` fixed part, `state.validators` array, `epoch`,
and `out`'s 8-byte `size` header. -/
def readable (m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.state (beaconStateMinBytes a.preset) p ∨
  Within (a.state + validatorsPartOffset m a) (validatorMemBytes * validatorsCount m a) p ∨
  Within a.epoch 8 p ∨
  Within a.out 8 p

/-- The function exposes the requested epoch, output capacity, and the validator
registry coordinates and activity epochs through its status, output and access pattern. -/
def publicByte (m : Memory) (a : Args) (p : Address) : Prop :=
  Within (a.state + validatorsOffset a.preset) 16 p ∨
  Within a.epoch 8 p ∨
  Within a.out 8 p ∨
  ∃ i < validatorsCount m a, Within (validatorAddr m a i + 104) 16 p

/-- Declared writable footprint: `out` buffer `[out, out + out.size)`. -/
def writable (m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.out (listSize m a.out) p

/-- Sufficient capacity: `out.size ≥ 24 + 8 * state.validators.count`. -/
def sufficient (m : Memory) (a : Args) : Prop :=
  24 + 8 * validatorsCount m a ≤ listSize m a.out

/-- Bytes written on success: the offset, count, and exactly the active indices. -/
def writtenOutput (a : Args) (count : Nat) (p : Address) : Prop :=
  Within (a.out + 8) (16 + 8 * count) p

theorem writtenOutput_within {m : Memory} {a : Args} {count : Nat} {p : Address}
    (hfit : 24 + 8 * count ≤ listSize m a.out) (hp : writtenOutput a count p) :
    writable m a p := by
  unfold writtenOutput Within at hp
  unfold writable Within
  omega

/-- Pre-call bytes in the output region outside the recorded writes are preserved. -/
def outputPreserved (m m' : Memory) (a : Args) (written : Address → Prop) : Prop :=
  ∀ p, writable m a p → ¬written p → m' p = m p

/-- Reference behaviour matching `EthLib.Consensus.getActiveValidatorIndices` and
`docs/reference/helpers.md`. -/
@[irreducible] def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  let indices := ref a.preset m a.state a.epoch
  if listSize m a.out < 24 + 8 * validatorsCount m a then
    status = Status.BUFFER_TOO_SMALL ∧ outputPreserved m m' a (fun _ => False)
  else
    status = Status.OK ∧
    HoldsU64 m' a.out (listSize m a.out) ∧
    listOffset m' a.out = 24 ∧
    listCount m' a.out = indices.length ∧
    outputPreserved m m' a (writtenOutput a indices.length) ∧
    ∀ i : Fin indices.length, HoldsU64 m' (a.out + 24 + 8 * i.val) indices[i].toNat

theorem result_tooSmall {m : Memory} {a : Args} {status : Nat} {m' : Memory}
    (hsmall : listSize m a.out < 24 + 8 * validatorsCount m a) :
    result m a status m' ↔
      status = Status.BUFFER_TOO_SMALL ∧ outputPreserved m m' a (fun _ => False) := by
  unfold result
  simp only [hsmall, ↓reduceIte]

theorem result_ok {m : Memory} {a : Args} {status : Nat} {m' : Memory}
    (hlarge : 24 + 8 * validatorsCount m a ≤ listSize m a.out) :
    result m a status m' ↔
      status = Status.OK ∧
      HoldsU64 m' a.out (listSize m a.out) ∧
      listOffset m' a.out = 24 ∧
      listCount m' a.out = (ref a.preset m a.state a.epoch).length ∧
      outputPreserved m m' a (writtenOutput a (ref a.preset m a.state a.epoch).length) ∧
      ∀ i : Fin (ref a.preset m a.state a.epoch).length,
        HoldsU64 m' (a.out + 24 + 8 * i.val) (ref a.preset m a.state a.epoch)[i].toNat := by
  unfold result
  have hnl : ¬(listSize m a.out < 24 + 8 * validatorsCount m a) := by omega
  simp only [hnl, ↓reduceIte]

/-- Documented stack bound per ISA (`112` own bytes plus callee `lantern_is_active_validator`
stack `8`/`0`/`0`). -/
def stackBytes : Isa → Nat
  | .x86_64 => 120
  | .arm64 => 112
  | .riscv64 => 112

/-- Function contract for `lantern_get_active_validator_indices` (`ARCHITECTURE.md` section 8). -/
def spec : Spec Args :=
  { name := "lantern_get_active_validator_indices"
    entry := entry
    readable := readable
    writable := writable
    state := fun _ _ _ => False
    resourceFootprint := fun _ _ _ => False
    result := result
    sufficient := sufficient
    secret := fun m a p => ¬publicByte m a p
    callees := ["lantern_is_active_validator"]
    effects := fun _ _ _ effs => effs = []
    stackBound := fun isa _ _ => stackBytes isa }

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a s m' _ hs hres
  have h1 : 24 + 8 * validatorsCount m a ≤ listSize m a.out := hs
  have h2 : result m a s m' := hres
  rw [result_ok h1] at h2
  rw [h2.1]
  decide

theorem ref_getElem_toNat (p : Preset) (m : Memory) (state epoch : Nat)
    (i : Nat) (hi : i < (ref p m state epoch).length) :
    (ref p m state epoch)[i].toNat =
      (collectActive p m state epoch 0 (validatorsCountAt p m state))[i]'(by
        rw [← ref_length_eq_collectActive]; exact hi) := by
  have h := congrArg (·[i]?) (ref_toNat_eq_collectActive p m state epoch)
  have hi' : i < (collectActive p m state epoch 0 (validatorsCountAt p m state)).length := by
    rw [← ref_length_eq_collectActive]; exact hi
  rw [List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some,
    List.getElem?_eq_getElem hi'] at h
  exact Option.some.inj h

theorem validatorsCount_lt_pow57 {m : Memory} {a : Args} (hent : entryFootprint m a) :
    validatorsCount m a < 2 ^ 57 := by
  have hge := hent.2.2.2.1
  have hfit := hent.2.2.2.2.1
  have hmin : 0 < beaconStateMinBytes a.preset := by cases a.preset <;> decide
  unfold Fits validatorMemBytes at hfit
  omega

theorem outReq_lt_2p64 {m : Memory} {a : Args} (hent : entryFootprint m a) :
    24 + 8 * validatorsCount m a < 2 ^ 64 := by
  have hlt := validatorsCount_lt_pow57 hent
  omega

theorem validatorAddr_mod8 {m : Memory} {a : Args} (hent : entryFootprint m a) (i : Nat) :
    validatorAddr m a i % 8 = 0 := by
  have hs := hent.1
  have hp := hent.2.2.1
  unfold validatorAddr validatorAddrAt validatorsPartOffset validatorMemBytes at *
  omega

theorem validatorAddr_fits {m : Memory} {a : Args} (hent : entryFootprint m a)
    {i : Nat} (hi : i < validatorsCount m a) :
    Fits (validatorAddr m a i) 128 := by
  have hfit := hent.2.2.2.2.1
  unfold Fits validatorAddr validatorAddrAt validatorsPartOffset validatorMemBytes at *
  have hm : 128 * (i + 1) ≤ 128 * validatorsCount m a := Nat.mul_le_mul_left 128 hi
  omega

theorem within_validator_of_lt {m : Memory} {a : Args} {i : Nat}
    (hi : i < validatorsCount m a) {q : Address}
    (hq : Within (validatorAddr m a i) 128 q) :
    Within (a.state + validatorsPartOffset m a) (validatorMemBytes * validatorsCount m a) q := by
  unfold Within validatorAddr validatorAddrAt validatorMemBytes at hq
  unfold Within validatorsPartOffset validatorMemBytes
  have hm : 128 * (i + 1) ≤ 128 * validatorsCount m a := Nat.mul_le_mul_left 128 hi
  omega


theorem public_readable {m : Memory} {a : Args} {p : Address}
    (hp : publicByte m a p) : readable m a p := by
  rcases hp with hp | hp | hp | ⟨i, hi, hp⟩
  · left
    have hoff : validatorsOffset a.preset + 16 ≤ beaconStateMinBytes a.preset := by
      cases a.preset <;> decide
    unfold Within at hp ⊢
    omega
  · exact Or.inr (Or.inr (Or.inl hp))
  · exact Or.inr (Or.inr (Or.inr hp))
  · right; left
    apply within_validator_of_lt hi
    unfold Within at hp ⊢
    omega

end Lantern.Reference.GetActiveValidatorIndices
