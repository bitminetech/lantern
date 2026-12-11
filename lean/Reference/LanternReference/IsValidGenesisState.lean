import EthLib.Consensus.Transition.Genesis
import LanternReference.Common

/-!
EthLib-backed reference and ISA-independent `Lantern.Contract.Spec` for
`lantern_is_valid_genesis_state` (`docs/reference/genesis.md`,
`EthLib.Consensus.isValidGenesisState`).

Role: L1. Leaf function (`phase0` × `mainnet`/`minimal`). Status `LANTERN_OK` (0) always.
Arguments: `(state, config, out)` where `state` points to a `BeaconState` buffer,
`config` points to a `Config` buffer (`CONFIG_SIZE = 1928`), and `out` points to an
8-byte `Boolean` (`u64`: `1` or `0`) output buffer.
-/
namespace Lantern.Reference.IsValidGenesisState

open Lantern.Reference
open Lantern.Contract
open Lantern.Models

/-- ABI and preset arguments of `lantern_is_valid_genesis_state(state, config, out)`. -/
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

/-- Byte offset of `BeaconState.genesis_time` (`8`). -/
def genesisTimeOffset : Nat := 8

/-- Byte offset of `BeaconState.validators` `PartRef` (`BeaconState_validators` in
`include/lantern.inc`), parameterized by preset. -/
def validatorsOffset : Preset → Nat
  | .mainnet => 0x80128
  | .minimal => 0x1128

/-- Byte offset of `BeaconState.validators.count` (`validatorsOffset + 8`). -/
def validatorsCountOffset (p : Preset) : Nat :=
  validatorsOffset p + 8

/-- Minimum fixed-part byte size of a valid `BeaconState` (`phase0` fixed size,
covering `BeaconState.genesis_time` and `BeaconState.validators` `PartRef`). -/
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

/-- Byte offset of `MIN_GENESIS_TIME` in `Config` (`CONFIG_MIN_GENESIS_TIME = 0x3a0`). -/
def configMinGenesisTimeOffset : Nat := 928

/-- Byte offset of `MIN_GENESIS_ACTIVE_VALIDATOR_COUNT` in `Config`
(`CONFIG_MIN_GENESIS_ACTIVE_VALIDATOR_COUNT = 0x3a8`). -/
def configMinGenesisActiveValidatorCountOffset : Nat := 936

/-- `state.genesis_time` read from memory. -/
def genesisTimeAt (m : Memory) (state : Nat) : Nat :=
  u64At m (state + genesisTimeOffset)

/-- Byte offset of the `validators` part within the `BeaconState` buffer. -/
def validatorsPartOffsetAt (p : Preset) (m : Memory) (state : Nat) : Nat :=
  u64At m (state + validatorsOffset p)

/-- Number of validators in `state.validators` (`PartRef.count`). -/
def validatorsCountAt (p : Preset) (m : Memory) (state : Nat) : Nat :=
  u64At m (state + validatorsCountOffset p)

/-- Address of `state.validators[i]` in memory. -/
def validatorAddrAt (p : Preset) (m : Memory) (state i : Nat) : Nat :=
  state + validatorsPartOffsetAt p m state + validatorMemBytes * i

/-- `state.validators[i].activation_epoch` read from memory. -/
def validatorActivationEpochAt (p : Preset) (m : Memory) (state i : Nat) : Nat :=
  u64At m (validatorAddrAt p m state i + validatorActivationEpochOffset)

/-- `state.validators[i].exit_epoch` read from memory. -/
def validatorExitEpochAt (p : Preset) (m : Memory) (state i : Nat) : Nat :=
  u64At m (validatorAddrAt p m state i + validatorExitEpochOffset)

/-- `config.MIN_GENESIS_TIME` read from memory. -/
def minGenesisTimeAt (m : Memory) (cfg : Nat) : Nat :=
  u64At m (cfg + configMinGenesisTimeOffset)

/-- `config.MIN_GENESIS_ACTIVE_VALIDATOR_COUNT` read from memory. -/
def minGenesisActiveValidatorCountAt (m : Memory) (cfg : Nat) : Nat :=
  u64At m (cfg + configMinGenesisActiveValidatorCountOffset)

def genesisTime (m : Memory) (a : Args) : Nat :=
  genesisTimeAt m a.state

def validatorsPartOffset (m : Memory) (a : Args) : Nat :=
  validatorsPartOffsetAt a.preset m a.state

def validatorsCount (m : Memory) (a : Args) : Nat :=
  validatorsCountAt a.preset m a.state

def validatorAddr (m : Memory) (a : Args) (i : Nat) : Nat :=
  validatorAddrAt a.preset m a.state i

def validatorActivationEpoch (m : Memory) (a : Args) (i : Nat) : Nat :=
  validatorActivationEpochAt a.preset m a.state i

def validatorExitEpoch (m : Memory) (a : Args) (i : Nat) : Nat :=
  validatorExitEpochAt a.preset m a.state i

def minGenesisTime (m : Memory) (a : Args) : Nat :=
  minGenesisTimeAt m a.config

def minGenesisActiveValidatorCount (m : Memory) (a : Args) : Nat :=
  minGenesisActiveValidatorCountAt m a.config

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

/-- Construct an `EthLib.Consensus.Config` carrying `MIN_GENESIS_TIME` and
`MIN_GENESIS_ACTIVE_VALIDATOR_COUNT` from memory at `cfg`. -/
@[irreducible] def configAt (m : Memory) (cfg : Nat) : EthLib.Consensus.Config :=
  { EthLib.Consensus.Config.mainnet with
    MIN_GENESIS_TIME := UInt64.ofNat (minGenesisTimeAt m cfg)
    MIN_GENESIS_ACTIVE_VALIDATOR_COUNT := UInt64.ofNat (minGenesisActiveValidatorCountAt m cfg) }

private theorem configAt_minGenesisTime (m : Memory) (cfg : Nat) :
    (configAt m cfg).MIN_GENESIS_TIME = UInt64.ofNat (minGenesisTimeAt m cfg) := by
  unfold configAt; rfl

private theorem configAt_minGenesisActiveValidatorCount (m : Memory) (cfg : Nat) :
    (configAt m cfg).MIN_GENESIS_ACTIVE_VALIDATOR_COUNT =
      UInt64.ofNat (minGenesisActiveValidatorCountAt m cfg) := by
  unfold configAt; rfl

private def validatorAt (p : Preset) (m : Memory) (state i : Nat) :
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
memory at `state`, populating `genesisTime` and `validators`. -/
@[irreducible] def stateAt (p : Preset) (m : Memory) (state : Nat) :
    EthLib.Consensus.BeaconState (toEthLibPreset p) .glamsterdam where
  genesisTime := UInt64.ofNat (genesisTimeAt m state)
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

private theorem stateAt_genesisTime (p : Preset) (m : Memory) (state : Nat) :
    (stateAt p m state).genesisTime = UInt64.ofNat (genesisTimeAt m state) := by
  unfold stateAt; rfl

private theorem stateAt_validators (p : Preset) (m : Memory) (state : Nat) :
    (stateAt p m state).validators.data =
      Array.ofFn (fun i : Fin (validatorsCountAt p m state) => validatorAt p m state i.val) := by
  unfold stateAt; rfl

/-- Recursive count of genesis-active validators (`activation_epoch = 0 ∧ exit_epoch ≠ 0`)
across `rem` remaining validators starting at `idx`. -/
def countActiveRem (m : Memory) (a : Args) (idx : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | rem + 1, acc =>
    let acc' :=
      if validatorActivationEpoch m a idx = 0 ∧ validatorExitEpoch m a idx ≠ 0
      then acc + 1 else acc
    countActiveRem m a (idx + 1) rem acc'

/-- Total count of validators in `state.validators` active at `GENESIS_EPOCH`. -/
def countActive (m : Memory) (a : Args) : Nat :=
  countActiveRem m a 0 (validatorsCount m a) 0

theorem countActiveRem_le (m : Memory) (a : Args) :
    ∀ rem idx acc, countActiveRem m a idx rem acc ≤ acc + rem
  | 0, _, acc => by simp [countActiveRem]
  | rem + 1, idx, acc => by
    simp only [countActiveRem]
    by_cases h : validatorActivationEpoch m a idx = 0 ∧ validatorExitEpoch m a idx ≠ 0
    · rw [ite_eq_left h]
      have ih := countActiveRem_le m a rem (idx + 1) (acc + 1)
      omega
    · rw [ite_eq_right h]
      have ih := countActiveRem_le m a rem (idx + 1) acc
      omega

theorem countActiveRem_acc (m : Memory) (a : Args) :
    ∀ rem idx acc, countActiveRem m a idx rem acc = acc + countActiveRem m a idx rem 0
  | 0, _, _ => by simp [countActiveRem]
  | rem + 1, idx, acc => by
    simp only [countActiveRem]
    by_cases h : validatorActivationEpoch m a idx = 0 ∧ validatorExitEpoch m a idx ≠ 0
    · rw [ite_eq_left h, ite_eq_left h]
      rw [countActiveRem_acc m a rem (idx + 1) (acc + 1)]
      rw [countActiveRem_acc m a rem (idx + 1) (0 + 1)]
      omega
    · rw [ite_eq_right h, ite_eq_right h]
      exact countActiveRem_acc m a rem (idx + 1) acc

private theorem isActive_validatorAt_iff (p : Preset) (m : Memory) (state i : Nat) :
    EthLib.Consensus.isActiveValidator (validatorAt p m state i) EthLib.Consensus.GENESIS_EPOCH =
      decide (validatorActivationEpochAt p m state i = 0 ∧
        validatorExitEpochAt p m state i ≠ 0) := by
  unfold EthLib.Consensus.isActiveValidator validatorAt EthLib.Consensus.GENESIS_EPOCH
  have hAct : (UInt64.ofNat (validatorActivationEpochAt p m state i)).toNat =
      validatorActivationEpochAt p m state i :=
    UInt64.toNat_ofNat_of_lt' (u64At_lt m _)
  have hEx : (UInt64.ofNat (validatorExitEpochAt p m state i)).toNat =
      validatorExitEpochAt p m state i :=
    UInt64.toNat_ofNat_of_lt' (u64At_lt m _)
  have hle : UInt64.ofNat (validatorActivationEpochAt p m state i) ≤ 0 ↔
      validatorActivationEpochAt p m state i = 0 := by
    change (UInt64.ofNat (validatorActivationEpochAt p m state i)).toNat ≤ (0 : UInt64).toNat ↔ _
    rw [hAct]
    change validatorActivationEpochAt p m state i ≤ 0 ↔ _
    omega
  have hlt : (0 : UInt64) < UInt64.ofNat (validatorExitEpochAt p m state i) ↔
      validatorExitEpochAt p m state i ≠ 0 := by
    change (0 : UInt64).toNat < (UInt64.ofNat (validatorExitEpochAt p m state i)).toNat ↔ _
    rw [hEx]
    change 0 < validatorExitEpochAt p m state i ↔ _
    omega
  simp only [Bool.decide_and]
  rw [decide_eq_decide.mpr hle, decide_eq_decide.mpr hlt]

private theorem countP_range_eq (m : Memory) (a : Args) :
    ∀ (rem idx : Nat),
      ((List.range rem).map (fun k => validatorAt a.preset m a.state (idx + k))).countP
        (fun v => EthLib.Consensus.isActiveValidator v EthLib.Consensus.GENESIS_EPOCH) =
      countActiveRem m a idx rem 0
  | 0, _ => by simp [countActiveRem]
  | rem + 1, idx => by
    rw [List.range_succ_eq_map, List.map_cons, List.countP_cons]
    have hhead :
        EthLib.Consensus.isActiveValidator (validatorAt a.preset m a.state (idx + 0))
          EthLib.Consensus.GENESIS_EPOCH =
        decide (validatorActivationEpoch m a idx = 0 ∧ validatorExitEpoch m a idx ≠ 0) :=
      isActive_validatorAt_iff a.preset m a.state idx
    have htail :
        (List.map (fun x => validatorAt a.preset m a.state (idx + x))
          (List.map Nat.succ (List.range rem))) =
        (List.range rem).map (fun k => validatorAt a.preset m a.state (idx + 1 + k)) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro k _
      dsimp only [Function.comp]
      rw [show idx + Nat.succ k = idx + 1 + k by omega]
    rw [htail, countP_range_eq m a rem (idx + 1)]
    simp only [countActiveRem, hhead]
    by_cases h : validatorActivationEpoch m a idx = 0 ∧ validatorExitEpoch m a idx ≠ 0
    · rw [ite_eq_left h, ite_eq_left (decide_eq_true h), countActiveRem_acc m a rem (idx + 1) (0 + 1)]
      omega
    · rw [ite_eq_right h, ite_eq_right (by simp [h])]
      exact (Nat.add_zero _).symm

private theorem length_filterMap_fst {α β : Type} (l : List (α × Nat))
    (p : α → Bool) (f : Nat → β) :
    (l.filterMap fun (x, idx) => if p x then some (f idx) else none).length =
      (l.map Prod.fst).countP p := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨x, idx⟩
    simp only [List.filterMap_cons, List.map_cons, List.countP_cons]
    cases h : p x <;> simp [ih]

private theorem map_fst_zipIdx {α : Type} (l : List α) :
    ∀ k, (l.zipIdx k).map Prod.fst = l := by
  induction l with
  | nil => intro _; rfl
  | cons hd tl ih =>
    intro k
    simp only [List.zipIdx_cons, List.map_cons, ih (k + 1)]

private theorem array_ofFn_toList_range {α : Type} (n : Nat) (g : Nat → α) :
    (Array.ofFn (fun i : Fin n => g i.val)).toList = (List.range n).map g := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp

/-- EthLib reference predicate: `EthLib.Consensus.isValidGenesisState`. -/
def isValidGenesisBool (m : Memory) (a : Args) : Bool :=
  EthLib.Consensus.isValidGenesisState (configAt m a.config) (stateAt a.preset m a.state)

theorem isValidGenesisBool_eq (m : Memory) (a : Args) :
    isValidGenesisBool m a =
      decide (minGenesisTime m a ≤ genesisTime m a ∧
        minGenesisActiveValidatorCount m a ≤ countActive m a) := by
  unfold isValidGenesisBool EthLib.Consensus.isValidGenesisState
  have hMinTime : (configAt m a.config).MIN_GENESIS_TIME.toNat = minGenesisTime m a := by
    rw [configAt_minGenesisTime]
    exact UInt64.toNat_ofNat_of_lt' (u64At_lt m _)
  have hGenTime : (stateAt a.preset m a.state).genesisTime.toNat = genesisTime m a := by
    rw [stateAt_genesisTime]
    exact UInt64.toNat_ofNat_of_lt' (u64At_lt m _)
  have hMinCnt : (configAt m a.config).MIN_GENESIS_ACTIVE_VALIDATOR_COUNT.toNat =
      minGenesisActiveValidatorCount m a := by
    rw [configAt_minGenesisActiveValidatorCount]
    exact UInt64.toNat_ofNat_of_lt' (u64At_lt m _)
  have hLeTime : (configAt m a.config).MIN_GENESIS_TIME ≤ (stateAt a.preset m a.state).genesisTime ↔
      minGenesisTime m a ≤ genesisTime m a := by
    change (configAt m a.config).MIN_GENESIS_TIME.toNat ≤
      (stateAt a.preset m a.state).genesisTime.toNat ↔ _
    rw [hMinTime, hGenTime]
  have hActiveLen :
      (EthLib.Consensus.getActiveValidatorIndices (stateAt a.preset m a.state)
        EthLib.Consensus.GENESIS_EPOCH).length = countActive m a := by
    unfold EthLib.Consensus.getActiveValidatorIndices
    rw [length_filterMap_fst (p := fun v => EthLib.Consensus.isActiveValidator v EthLib.Consensus.GENESIS_EPOCH)
      (f := fun idx => idx.toUInt64)]
    rw [map_fst_zipIdx, stateAt_validators, array_ofFn_toList_range]
    have hmap : (List.range (validatorsCountAt a.preset m a.state)).map
        (fun k => validatorAt a.preset m a.state k) =
        (List.range (validatorsCountAt a.preset m a.state)).map
          (fun k => validatorAt a.preset m a.state (0 + k)) := by
      apply List.map_congr_left
      intro k _; rw [Nat.zero_add]
    rw [hmap]
    exact countP_range_eq m a (validatorsCount m a) 0
  rw [hMinCnt, hActiveLen]
  simp only [Bool.decide_and]
  rw [decide_eq_decide.mpr hLeTime]

/-- Caller must:
- `state` is an 8-byte aligned, non-wrapping `BeaconState` buffer covering its fixed
  prefix (`Fits state (beaconStateMinBytes a.preset)`).
- `state.validators` `PartRef` points to an 8-byte aligned, non-wrapping `Validator`
  array after the fixed prefix (`validatorsPartOffset m a % 8 = 0`,
  `beaconStateMinBytes a.preset ≤ validatorsPartOffset m a`, and
  `Fits (a.state + validatorsPartOffset m a) (validatorMemBytes * validatorsCount m a)`).
- `config` is an 8-byte aligned, non-wrapping `Config` buffer (`Fits config configSize`).
- `out` is an 8-byte aligned, non-wrapping 8-byte `Boolean` (`u64`) output buffer (`Fits out 8`).
- `out` is byte-disjoint from `state`'s fixed prefix, `state.validators` array, and `config`. -/
def entry (m : Memory) (a : Args) : Prop :=
  a.state % 8 = 0 ∧ Fits a.state (beaconStateMinBytes a.preset) ∧
  validatorsPartOffset m a % 8 = 0 ∧ beaconStateMinBytes a.preset ≤ validatorsPartOffset m a ∧
  Fits (a.state + validatorsPartOffset m a) (validatorMemBytes * validatorsCount m a) ∧
  a.config % 8 = 0 ∧ Fits a.config configSize ∧
  a.out % 8 = 0 ∧ Fits a.out 8 ∧
  Apart a.out 8 a.state (beaconStateMinBytes a.preset) ∧
  Apart a.out 8 (a.state + validatorsPartOffset m a) (validatorMemBytes * validatorsCount m a) ∧
  Apart a.out 8 a.config configSize

/-- Declared readable footprint: `state`'s fixed prefix, `state.validators` array, and `config`. -/
def readable (m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.state (beaconStateMinBytes a.preset) p ∨
  Within (a.state + validatorsPartOffset m a) (validatorMemBytes * validatorsCount m a) p ∨
  Within a.config configSize p

/-- Declared writable footprint: the 8-byte `out` buffer. -/
def writable (_m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.out 8 p

/-- Reference behaviour: always returns `LANTERN_OK` (0) and writes `1` or `0` (as u64)
matching `EthLib.Consensus.isValidGenesisState`. -/
def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧ HoldsU64 m' a.out (if isValidGenesisBool m a then 1 else 0)

/-- Function contract for `lantern_is_valid_genesis_state` (`ARCHITECTURE.md` section 8). -/
def spec : Spec Args where
  name := "lantern_is_valid_genesis_state"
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

end Lantern.Reference.IsValidGenesisState
