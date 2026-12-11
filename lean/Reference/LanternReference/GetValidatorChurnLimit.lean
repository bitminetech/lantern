import EthLib.Consensus.Accessors
import LanternReference.Common

/-!
EthLib-backed reference and ISA-independent `Lantern.Contract.Spec` for
`lantern_get_validator_churn_limit` (`docs/reference/epoch-processing.md`,
`EthLib.Consensus.getValidatorChurnLimit`).

Role: L1. Leaf function (`phase0..deneb` × `mainnet`/`minimal`). Status `LANTERN_OK` (0) always.
Arguments: `(state, config, out)` where `state` points to a `BeaconState` buffer,
`config` points to a `Config` buffer with non-zero `CHURN_LIMIT_QUOTIENT`, and
`out` points to an 8-byte `u64` output buffer.
-/
namespace Lantern.Reference.GetValidatorChurnLimit

open Lantern.Reference
open Lantern.Contract
open Lantern.Models

/-- ABI and preset arguments of `lantern_get_validator_churn_limit(state, config, out)`. -/
structure Args where
  preset : Preset
  state : Nat
  config : Nat
  out : Nat
  deriving DecidableEq, Repr

/-- Pointer arguments in core ABI order (`state`, `config`, `out`). -/
def argsList (a : Args) : List Nat := [a.state, a.config, a.out]

/-- Map `Lantern.Models.Preset` to `EthLib.Consensus.Preset`. -/
def toEthLibPreset : Preset → EthLib.Consensus.Preset
  | .mainnet => EthLib.Consensus.Preset.mainnet
  | .minimal => EthLib.Consensus.Preset.minimal

/-- Byte offset of `BeaconState.slot` (`include/types.inc`), invariant across all forks and presets. -/
def beaconStateSlotOffset : Nat := 0x30

/-- Byte offset of `BeaconState.validators` `PartRef` (`BeaconState_validators` in
`include/lantern.inc`), invariant across all forks and parameterized by preset. -/
def validatorsOffset : Preset → Nat
  | .mainnet => 0x80128
  | .minimal => 0x1128

/-- Byte offset of `BeaconState.validators.count` (`validatorsOffset + 8`). -/
def validatorsCountOffset (p : Preset) : Nat :=
  validatorsOffset p + 8

/-- Minimum fixed-part byte size of a valid `BeaconState` (`phase0` fixed size,
covering `BeaconState.slot` and `BeaconState.validators` `PartRef`). -/
def beaconStateMinBytes : Preset → Nat
  | .mainnet => 0x2901e8
  | .minimal => 0x1be8

/-- Size in bytes of one `Validator` record (`Validator__mem` in `include/types.inc`). -/
def validatorMemBytes : Nat := 128

/-- Byte offset of `Validator.activation_epoch` within `Validator` (`104`). -/
def validatorActivationEpochOffset : Nat := 104

/-- Byte offset of `Validator.exit_epoch` within `Validator` (`112`). -/
def validatorExitEpochOffset : Nat := 112

/-- Total byte size of `Config` (`CONFIG_SIZE` in `include/lantern.inc`). -/
def configSize : Nat := 1928

/-- Byte offset of `MIN_PER_EPOCH_CHURN_LIMIT` in `Config` (`152`). -/
def minPerEpochChurnLimitOffset : Nat := 152

/-- Byte offset of `CHURN_LIMIT_QUOTIENT` in `Config` (`160`). -/
def churnLimitQuotientOffset : Nat := 160

/-- `LOG2_SLOTS_PER_EPOCH` by preset (`include/{mainnet,minimal}/preset.inc`). -/
def log2SlotsPerEpoch : Preset → Nat
  | .mainnet => 5
  | .minimal => 3

/-- `SLOTS_PER_EPOCH` by preset (`2 ^ log2SlotsPerEpoch`). -/
def slotsPerEpoch : Preset → Nat
  | .mainnet => 32
  | .minimal => 8

theorem slotsPerEpoch_eq (p : Preset) :
    (toEthLibPreset p).SLOTS_PER_EPOCH = UInt64.ofNat (slotsPerEpoch p) := by
  cases p <;> rfl

theorem slotsPerEpoch_pos (p : Preset) : 0 < slotsPerEpoch p := by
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

/-- `state.slot` read from memory. -/
def stateSlotAt (m : Memory) (state : Nat) : Nat :=
  u64At m (state + beaconStateSlotOffset)

/-- Current epoch `state.slot / SLOTS_PER_EPOCH`. -/
def currentEpochAt (p : Preset) (m : Memory) (state : Nat) : Nat :=
  stateSlotAt m state / slotsPerEpoch p

def currentEpoch (m : Memory) (a : Args) : Nat :=
  currentEpochAt a.preset m a.state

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

/-- Read `state.validators[i].activation_epoch` from memory. -/
def validatorActivationEpochAt (p : Preset) (m : Memory) (state : Nat) (i : Nat) : Nat :=
  u64At m (validatorAddrAt p m state i + validatorActivationEpochOffset)

/-- Read `state.validators[i].exit_epoch` from memory. -/
def validatorExitEpochAt (p : Preset) (m : Memory) (state : Nat) (i : Nat) : Nat :=
  u64At m (validatorAddrAt p m state i + validatorExitEpochOffset)

def validatorActivationEpoch (m : Memory) (a : Args) (i : Nat) : Nat :=
  validatorActivationEpochAt a.preset m a.state i

def validatorExitEpoch (m : Memory) (a : Args) (i : Nat) : Nat :=
  validatorExitEpochAt a.preset m a.state i

/-- Read `config.MIN_PER_EPOCH_CHURN_LIMIT` from memory. -/
def minPerEpochChurnLimit (m : Memory) (a : Args) : Nat :=
  u64At m (a.config + minPerEpochChurnLimitOffset)

/-- Read `config.CHURN_LIMIT_QUOTIENT` from memory. -/
def churnLimitQuotient (m : Memory) (a : Args) : Nat :=
  u64At m (a.config + churnLimitQuotientOffset)

/-- Whether `state.validators[i]` is active at `currentEpochAt p m state`. -/
def isActiveAt (p : Preset) (m : Memory) (state : Nat) (i : Nat) : Bool :=
  decide (validatorActivationEpochAt p m state i ≤ currentEpochAt p m state ∧
    currentEpochAt p m state < validatorExitEpochAt p m state i)

/-- Recursive loop count of active validators over `rem` remaining validators starting at `idx`. -/
def activeCountRem (p : Preset) (m : Memory) (state : Nat) (idx : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | rem + 1, acc =>
    activeCountRem p m state (idx + 1) rem
      (if isActiveAt p m state idx then acc + 1 else acc)

/-- Total active validators in `state` at its current epoch. -/
def activeCount (m : Memory) (a : Args) : Nat :=
  activeCountRem a.preset m a.state 0 (validatorsCount m a) 0

/-- Expected `get_validator_churn_limit` result:
`max(MIN_PER_EPOCH_CHURN_LIMIT, active_count / CHURN_LIMIT_QUOTIENT)`. -/
def expectedChurnLimit (m : Memory) (a : Args) : Nat :=
  max (minPerEpochChurnLimit m a) (activeCount m a / churnLimitQuotient m a)

theorem activeCountRem_acc (p : Preset) (m : Memory) (state : Nat) :
    ∀ rem idx acc, activeCountRem p m state idx rem acc = acc + activeCountRem p m state idx rem 0
  | 0, _, _ => by simp [activeCountRem]
  | rem + 1, idx, acc => by
    simp only [activeCountRem]
    by_cases h : isActiveAt p m state idx = true
    · simp only [h, ↓reduceIte]
      rw [activeCountRem_acc p m state rem (idx + 1) (acc + 1)]
      rw [activeCountRem_acc p m state rem (idx + 1) 1]
      omega
    · have hf : isActiveAt p m state idx = false := Bool.eq_false_iff.mpr h
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      exact activeCountRem_acc p m state rem (idx + 1) acc

theorem activeCountRem_le (p : Preset) (m : Memory) (state : Nat) :
    ∀ rem idx acc, activeCountRem p m state idx rem acc ≤ acc + rem
  | 0, _, acc => by simp [activeCountRem]
  | rem + 1, idx, acc => by
    simp only [activeCountRem]
    by_cases h : isActiveAt p m state idx = true
    · simp only [h, ↓reduceIte]
      have ih := activeCountRem_le p m state rem (idx + 1) (acc + 1)
      omega
    · have hf : isActiveAt p m state idx = false := Bool.eq_false_iff.mpr h
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      have ih := activeCountRem_le p m state rem (idx + 1) acc
      omega

theorem activeCount_le (m : Memory) (a : Args) : activeCount m a ≤ validatorsCount m a := by
  simpa [activeCount] using activeCountRem_le a.preset m a.state (validatorsCount m a) 0 0

theorem activeCount_lt (m : Memory) (a : Args) : activeCount m a < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (activeCount_le m a) (u64At_lt m _)

theorem expectedChurnLimit_lt (m : Memory) (a : Args) : expectedChurnLimit m a < 2 ^ 64 := by
  unfold expectedChurnLimit
  have hmin : minPerEpochChurnLimit m a < 2 ^ 64 := u64At_lt m _
  have hq : activeCount m a / churnLimitQuotient m a ≤ activeCount m a := Nat.div_le_self _ _
  have hact : activeCount m a < 2 ^ 64 := activeCount_lt m a
  omega

/-- Construct an `EthLib.Consensus.Config` carrying `MIN_PER_EPOCH_CHURN_LIMIT` and
`CHURN_LIMIT_QUOTIENT` from memory at `cfg`. -/
def configAt (m : Memory) (cfg : Nat) : EthLib.Consensus.Config :=
  { EthLib.Consensus.Config.mainnet with
    MIN_PER_EPOCH_CHURN_LIMIT := UInt64.ofNat (u64At m (cfg + minPerEpochChurnLimitOffset))
    CHURN_LIMIT_QUOTIENT := UInt64.ofNat (u64At m (cfg + churnLimitQuotientOffset)) }

private def validatorAt (p : Preset) (m : Memory) (state : Nat) (i : Nat) :
    EthLib.Consensus.Validator where
  pubkey := ⟨Vector.replicate 48 0⟩
  withdrawalCredentials := Vector.replicate 32 0
  effectiveBalance := 0
  slashed := false
  activationEligibilityEpoch := 0
  activationEpoch := UInt64.ofNat (validatorActivationEpochAt p m state i)
  exitEpoch := UInt64.ofNat (validatorExitEpochAt p m state i)
  withdrawableEpoch := 0

/-- Construct an `EthLib.Consensus.BeaconState (toEthLibPreset p) .glamsterdam` from
memory at `state`, populating `slot` and `validators`. -/
def stateAt (p : Preset) (m : Memory) (state : Nat) :
    EthLib.Consensus.BeaconState (toEthLibPreset p) .glamsterdam where
  genesisTime := 0
  genesisValidatorsRoot := Vector.replicate 32 0
  slot := UInt64.ofNat (stateSlotAt m state)
  forkVersions := ⟨Vector.replicate 4 0, Vector.replicate 4 0, 0⟩
  latestBlockHeader := ⟨0, 0, Vector.replicate 32 0, Vector.replicate 32 0, Vector.replicate 32 0⟩
  blockRoots := .ofVector (Vector.replicate _ (Vector.replicate 32 0))
  stateRoots := .ofVector (Vector.replicate _ (Vector.replicate 32 0))
  historicalRoots := ⟨#[], by simp⟩
  eth1Data := fun _ => ⟨Vector.replicate 32 0, 0, Vector.replicate 32 0⟩
  eth1DataVotes := fun _ => ⟨#[], by simp⟩
  eth1DepositIndex := fun _ => 0
  validators := .ofData
    (Array.ofFn fun i : Fin (validatorsCountAt p m state) => validatorAt p m state i.val)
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

private theorem getCurrentEpoch_stateAt (p : Preset) (m : Memory) (state : Nat) :
    EthLib.Consensus.getCurrentEpoch (stateAt p m state) =
      UInt64.ofNat (currentEpochAt p m state) := by
  unfold EthLib.Consensus.getCurrentEpoch EthLib.Consensus.computeEpochAtSlot
  change UInt64.ofNat (stateSlotAt m state) / (toEthLibPreset p).SLOTS_PER_EPOCH =
    UInt64.ofNat (currentEpochAt p m state)
  rw [slotsPerEpoch_eq]
  apply UInt64.toNat_inj.mp
  have hslot_lt : stateSlotAt m state < 2 ^ 64 := u64At_lt m _
  have hspe_lt : slotsPerEpoch p < 2 ^ 64 := by cases p <;> decide
  have hcur_lt : currentEpochAt p m state < 2 ^ 64 := by
    unfold currentEpochAt
    exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hslot_lt
  rw [UInt64.toNat_div, UInt64.toNat_ofNat_of_lt' hslot_lt,
    UInt64.toNat_ofNat_of_lt' hspe_lt, UInt64.toNat_ofNat_of_lt' hcur_lt]
  rfl

private theorem isActiveValidator_validatorAt (p : Preset) (m : Memory) (state : Nat) (i : Nat) :
    EthLib.Consensus.isActiveValidator (validatorAt p m state i)
      (UInt64.ofNat (currentEpochAt p m state)) = isActiveAt p m state i := by
  unfold EthLib.Consensus.isActiveValidator isActiveAt validatorAt
  have hact_lt : validatorActivationEpochAt p m state i < 2 ^ 64 := u64At_lt m _
  have hex_lt : validatorExitEpochAt p m state i < 2 ^ 64 := u64At_lt m _
  have hcur_lt : currentEpochAt p m state < 2 ^ 64 := by
    unfold currentEpochAt
    exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (u64At_lt m _)
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_iff]
  have h1 : (UInt64.ofNat (validatorActivationEpochAt p m state i) ≤
      UInt64.ofNat (currentEpochAt p m state)) ↔
      validatorActivationEpochAt p m state i ≤ currentEpochAt p m state := by
    change (UInt64.ofNat (validatorActivationEpochAt p m state i)).toNat ≤
      (UInt64.ofNat (currentEpochAt p m state)).toNat ↔ _
    rw [UInt64.toNat_ofNat_of_lt' hact_lt, UInt64.toNat_ofNat_of_lt' hcur_lt]
  have h2 : (UInt64.ofNat (currentEpochAt p m state) <
      UInt64.ofNat (validatorExitEpochAt p m state i)) ↔
      currentEpochAt p m state < validatorExitEpochAt p m state i := by
    change (UInt64.ofNat (currentEpochAt p m state)).toNat <
      (UInt64.ofNat (validatorExitEpochAt p m state i)).toNat ↔ _
    rw [UInt64.toNat_ofNat_of_lt' hcur_lt, UInt64.toNat_ofNat_of_lt' hex_lt]
  exact ⟨fun ⟨a, b⟩ => ⟨h1.mp a, h2.mp b⟩, fun ⟨a, b⟩ => ⟨h1.mpr a, h2.mpr b⟩⟩

private theorem active_zipIdx_filterMap_length (p : Preset) (m : Memory) (state : Nat) :
    ∀ rem idx,
      ((List.range rem).map (fun k => validatorAt p m state (idx + k)) |>.zipIdx idx |>.filterMap
        fun (v, j) => if EthLib.Consensus.isActiveValidator v (UInt64.ofNat (currentEpochAt p m state))
          then some j.toUInt64 else none).length =
      activeCountRem p m state idx rem 0
  | 0, _ => by simp [activeCountRem]
  | rem + 1, idx => by
    simp only [List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_zero,
      List.zipIdx_cons, List.filterMap_cons, activeCountRem]
    have hact := isActiveValidator_validatorAt p m state idx
    have htail :
        (List.map ((fun k => validatorAt p m state (idx + k)) ∘ Nat.succ) (List.range rem)) =
        (List.map (fun x => validatorAt p m state ((idx + 1) + x)) (List.range rem)) := by
      apply List.map_congr_left
      intro k _
      have hadd : idx + k.succ = (idx + 1) + k := by omega
      simp [hadd]
    rw [htail]
    have ih := active_zipIdx_filterMap_length p m state rem (idx + 1)
    by_cases ha : isActiveAt p m state idx = true
    · have ha' : EthLib.Consensus.isActiveValidator (validatorAt p m state idx)
          (UInt64.ofNat (currentEpochAt p m state)) = true := by rw [hact]; exact ha
      simp only [ha, ha', ↓reduceIte, List.length_cons]
      rw [ih, activeCountRem_acc p m state rem (idx + 1) 1]
      omega
    · have hf : isActiveAt p m state idx = false := Bool.eq_false_iff.mpr ha
      have hf' : EthLib.Consensus.isActiveValidator (validatorAt p m state idx)
          (UInt64.ofNat (currentEpochAt p m state)) = false := by rw [hact]; exact hf
      simp only [hf, hf', Bool.false_eq_true, ↓reduceIte]
      exact ih

private theorem stateAt_validators (p : Preset) (m : Memory) (state : Nat) :
    (stateAt p m state).validators.data =
      Array.ofFn (fun i : Fin (validatorsCountAt p m state) => validatorAt p m state i.val) :=
  rfl

private theorem array_ofFn_toList_eq_range {α : Type} (n : Nat) (f : Nat → α) :
    (Array.ofFn (fun i : Fin n => f i.val)).toList = (List.range n).map f := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp

private theorem getActiveValidatorIndices_length (p : Preset) (m : Memory) (state : Nat) :
    (EthLib.Consensus.getActiveValidatorIndices (stateAt p m state)
      (EthLib.Consensus.getCurrentEpoch (stateAt p m state))).length =
    activeCountRem p m state 0 (validatorsCountAt p m state) 0 := by
  unfold EthLib.Consensus.getActiveValidatorIndices
  rw [getCurrentEpoch_stateAt, stateAt_validators]
  rw [show (Array.ofFn (fun i : Fin (validatorsCountAt p m state) => validatorAt p m state i.val)).toList =
      (List.range (validatorsCountAt p m state)).map (fun k => validatorAt p m state (0 + k)) from by
    simpa only [Nat.zero_add] using array_ofFn_toList_eq_range (validatorsCountAt p m state) (validatorAt p m state)]
  exact active_zipIdx_filterMap_length p m state (validatorsCountAt p m state) 0

/-- Caller must:
- `state` is an 8-byte aligned, non-wrapping `BeaconState` buffer covering its fixed
  prefix (`Fits state (beaconStateMinBytes a.preset)`).
- `state.validators` `PartRef` points to an 8-byte aligned, non-wrapping `Validator`
  array after the fixed prefix (`validatorsPartOffset m a % 8 = 0`,
  `beaconStateMinBytes a.preset ≤ validatorsPartOffset m a`, and
  `Fits (a.state + validatorsPartOffset m a) (validatorMemBytes * validatorsCount m a)`).
- `config` is an 8-byte aligned, non-wrapping `Config` buffer (`Fits a.config configSize`)
  with non-zero `CHURN_LIMIT_QUOTIENT` (`0 < churnLimitQuotient m a`).
- `out` is an 8-byte aligned, non-wrapping 8-byte `u64` output buffer (`Fits out 8`),
  byte-disjoint from `state`'s fixed prefix, `state.validators` array, and `config`. -/
def entry (m : Memory) (a : Args) : Prop :=
  a.state % 8 = 0 ∧ Fits a.state (beaconStateMinBytes a.preset) ∧
  validatorsPartOffset m a % 8 = 0 ∧ beaconStateMinBytes a.preset ≤ validatorsPartOffset m a ∧
  Fits (a.state + validatorsPartOffset m a) (validatorMemBytes * validatorsCount m a) ∧
  a.config % 8 = 0 ∧ Fits a.config configSize ∧
  0 < churnLimitQuotient m a ∧
  a.out % 8 = 0 ∧ Fits a.out 8 ∧
  Apart a.out 8 a.state (beaconStateMinBytes a.preset) ∧
  Apart a.out 8 (a.state + validatorsPartOffset m a) (validatorMemBytes * validatorsCount m a) ∧
  Apart a.out 8 a.config configSize

theorem getValidatorChurnLimit_stateAt_eq (m : Memory) (a : Args) (hent : entry m a) :
    EthLib.Consensus.getValidatorChurnLimit (configAt m a.config) (stateAt a.preset m a.state) =
      .ok (UInt64.ofNat (expectedChurnLimit m a)) := by
  have hq_pos : 0 < churnLimitQuotient m a := hent.2.2.2.2.2.2.2.1
  have hq_lt : churnLimitQuotient m a < 2 ^ 64 := u64At_lt m _
  have hmin_lt : minPerEpochChurnLimit m a < 2 ^ 64 := u64At_lt m _
  have hact_lt : activeCount m a < 2 ^ 64 := activeCount_lt m a
  have hlen : (EthLib.Consensus.getActiveValidatorIndices (stateAt a.preset m a.state)
      (EthLib.Consensus.getCurrentEpoch (stateAt a.preset m a.state))).length =
      activeCount m a :=
    getActiveValidatorIndices_length a.preset m a.state
  have hq_ne : (configAt m a.config).CHURN_LIMIT_QUOTIENT ≠ 0 := by
    intro hz
    have h0 := congrArg UInt64.toNat hz
    change (UInt64.ofNat (churnLimitQuotient m a)).toNat = 0 at h0
    rw [UInt64.toNat_ofNat_of_lt' hq_lt] at h0
    omega
  unfold EthLib.Consensus.getValidatorChurnLimit
  dsimp only
  rw [hlen]
  unfold EthLib.Consensus.liftArith EthLib.Base.Uint64.divChecked
  rw [ite_eq_right hq_ne]
  dsimp only [Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure]
  apply congrArg Except.ok
  apply UInt64.toNat_inj.mp
  have hdiv_toNat : (UInt64.ofNat (activeCount m a) / (configAt m a.config).CHURN_LIMIT_QUOTIENT).toNat =
      activeCount m a / churnLimitQuotient m a := by
    change (UInt64.ofNat (activeCount m a) / UInt64.ofNat (churnLimitQuotient m a)).toNat = _
    rw [UInt64.toNat_div, UInt64.toNat_ofNat_of_lt' hact_lt, UInt64.toNat_ofNat_of_lt' hq_lt]
  have hdiv_lt : activeCount m a / churnLimitQuotient m a < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hact_lt
  have hmin_toNat : (configAt m a.config).MIN_PER_EPOCH_CHURN_LIMIT.toNat = minPerEpochChurnLimit m a := by
    change (UInt64.ofNat (minPerEpochChurnLimit m a)).toNat = _
    exact UInt64.toNat_ofNat_of_lt' hmin_lt
  have hmax : (max (configAt m a.config).MIN_PER_EPOCH_CHURN_LIMIT
      (UInt64.ofNat (activeCount m a) / (configAt m a.config).CHURN_LIMIT_QUOTIENT)).toNat =
      max (configAt m a.config).MIN_PER_EPOCH_CHURN_LIMIT.toNat
        (UInt64.ofNat (activeCount m a) / (configAt m a.config).CHURN_LIMIT_QUOTIENT).toNat := by
    by_cases hle : (configAt m a.config).MIN_PER_EPOCH_CHURN_LIMIT ≤
        (UInt64.ofNat (activeCount m a) / (configAt m a.config).CHURN_LIMIT_QUOTIENT)
    · have hle' : (configAt m a.config).MIN_PER_EPOCH_CHURN_LIMIT.toNat ≤
          (UInt64.ofNat (activeCount m a) / (configAt m a.config).CHURN_LIMIT_QUOTIENT).toNat := hle
      have h1 : max (configAt m a.config).MIN_PER_EPOCH_CHURN_LIMIT
          (UInt64.ofNat (activeCount m a) / (configAt m a.config).CHURN_LIMIT_QUOTIENT) =
          (UInt64.ofNat (activeCount m a) / (configAt m a.config).CHURN_LIMIT_QUOTIENT) := by
        change (if (configAt m a.config).MIN_PER_EPOCH_CHURN_LIMIT ≤
            (UInt64.ofNat (activeCount m a) / (configAt m a.config).CHURN_LIMIT_QUOTIENT)
            then (UInt64.ofNat (activeCount m a) / (configAt m a.config).CHURN_LIMIT_QUOTIENT)
            else (configAt m a.config).MIN_PER_EPOCH_CHURN_LIMIT) = _
        rw [ite_eq_left hle]
      rw [h1, Nat.max_eq_right hle']
    · have hlt' : (UInt64.ofNat (activeCount m a) / (configAt m a.config).CHURN_LIMIT_QUOTIENT).toNat <
          (configAt m a.config).MIN_PER_EPOCH_CHURN_LIMIT.toNat := by
        have : ¬ (configAt m a.config).MIN_PER_EPOCH_CHURN_LIMIT.toNat ≤
            (UInt64.ofNat (activeCount m a) / (configAt m a.config).CHURN_LIMIT_QUOTIENT).toNat := hle
        omega
      have h1 : max (configAt m a.config).MIN_PER_EPOCH_CHURN_LIMIT
          (UInt64.ofNat (activeCount m a) / (configAt m a.config).CHURN_LIMIT_QUOTIENT) =
          (configAt m a.config).MIN_PER_EPOCH_CHURN_LIMIT := by
        change (if (configAt m a.config).MIN_PER_EPOCH_CHURN_LIMIT ≤
            (UInt64.ofNat (activeCount m a) / (configAt m a.config).CHURN_LIMIT_QUOTIENT)
            then (UInt64.ofNat (activeCount m a) / (configAt m a.config).CHURN_LIMIT_QUOTIENT)
            else (configAt m a.config).MIN_PER_EPOCH_CHURN_LIMIT) = _
        rw [ite_eq_right hle]
      rw [h1, Nat.max_eq_left (Nat.le_of_lt hlt')]
  have hexp_lt : expectedChurnLimit m a < 2 ^ 64 := expectedChurnLimit_lt m a
  rw [hmax, hmin_toNat, hdiv_toNat, UInt64.toNat_ofNat_of_lt' hexp_lt]
  rfl

/-- Declared readable footprint: the `state` fixed prefix, `state.validators` array,
and `config`. -/
def readable (m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.state (beaconStateMinBytes a.preset) p ∨
  Within (a.state + validatorsPartOffset m a) (validatorMemBytes * validatorsCount m a) p ∨
  Within a.config configSize p

/-- Declared writable footprint: the 8-byte `out` buffer. -/
def writable (_m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.out 8 p

/-- Reference behaviour: always returns `LANTERN_OK` (`0`) and writes the validator
churn limit matching `EthLib.Consensus.Accessors.getValidatorChurnLimit` as an 8-byte
little-endian `u64` to `out`. -/
def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧
  ∃ outVal,
    EthLib.Consensus.getValidatorChurnLimit (configAt m a.config) (stateAt a.preset m a.state) =
      .ok outVal ∧
    HoldsU64 m' a.out outVal.toNat

theorem result_iff {m : Memory} {a : Args} {status : Nat} {m' : Memory} (hent : entry m a) :
    result m a status m' ↔ status = Status.OK ∧ HoldsU64 m' a.out (expectedChurnLimit m a) := by
  unfold result
  rw [getValidatorChurnLimit_stateAt_eq m a hent]
  constructor
  · rintro ⟨hs, outVal, hok, hhold⟩
    cases hok
    have hto : (UInt64.ofNat (expectedChurnLimit m a)).toNat = expectedChurnLimit m a :=
      UInt64.toNat_ofNat_of_lt' (expectedChurnLimit_lt m a)
    exact ⟨hs, hto ▸ hhold⟩
  · rintro ⟨hs, hhold⟩
    have hto : (UInt64.ofNat (expectedChurnLimit m a)).toNat = expectedChurnLimit m a :=
      UInt64.toNat_ofNat_of_lt' (expectedChurnLimit_lt m a)
    exact ⟨hs, _, rfl, hto.symm ▸ hhold⟩

/-- Function contract for `lantern_get_validator_churn_limit` (`ARCHITECTURE.md` section 8). -/
def spec : Spec Args where
  name := "lantern_get_validator_churn_limit"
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
  stackBound
    | .x86_64, _, _ => 8
    | .arm64, _, _ => 0
    | .riscv64, _, _ => 0

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a s m' _ _ h
  rw [h.1]
  decide

end Lantern.Reference.GetValidatorChurnLimit
