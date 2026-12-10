import EthLib.Consensus.Transition.Withdrawals
import LanternReference.Common

/-!
EthLib-backed reference and ISA-independent `Lantern.Contract.Spec` for
`lantern_update_next_withdrawal_index` (`docs/reference/block-processing.md`,
`EthLib.Consensus.updateNextWithdrawalIndex`).

Role: L1. Leaf function (`<fork>.o`, capella..gloas × 2 presets). Status `LANTERN_OK` (0) always.
Arguments: `(state, withdrawals)` where `state` points to a `BeaconState` buffer and
`withdrawals` points to a `Withdrawals` value (`List Withdrawal MAX_WITHDRAWALS_PER_PAYLOAD`).
-/
namespace Lantern.Reference.UpdateNextWithdrawalIndex

open Lantern.Reference
open Lantern.Contract
open Lantern.Models

/-- ABI, preset, and fork arguments of `lantern_update_next_withdrawal_index(state, withdrawals)`. -/
structure Args where
  preset : Preset
  fork : Fork
  state : Nat
  withdrawals : Nat
  deriving DecidableEq, Repr

/-- Pointer arguments in core ABI order (`state`, `withdrawals`). -/
def argsList (a : Args) : List Nat := [a.state, a.withdrawals]

/-- Map `Lantern.Models.Preset` to `EthLib.Consensus.Preset`. -/
def toEthLibPreset : Preset → EthLib.Consensus.Preset
  | .mainnet => EthLib.Consensus.Preset.mainnet
  | .minimal => EthLib.Consensus.Preset.minimal

/-- Supported forks for `lantern_update_next_withdrawal_index` (`capella..gloas`). -/
def isSupportedFork : Fork → Bool
  | .capella | .deneb | .electra | .fulu | .gloas => true
  | _ => false

/-- Byte offset of `BeaconState.next_withdrawal_index` (`include/types.inc`). -/
def nextWithdrawalIndexOffset (p : Preset) (fk : Fork) : Nat :=
  match p, fk with
  | .mainnet, .gloas => 0x29c278
  | .mainnet, _ => 0x29c268
  | .minimal, .gloas => 0x2878
  | .minimal, _ => 0x2868

/-- Minimum fixed-part byte span of `BeaconState` covering `next_withdrawal_index`. -/
def beaconStateMinBytes (p : Preset) (fk : Fork) : Nat :=
  nextWithdrawalIndexOffset p fk + 8

/-- `MAX_WITHDRAWALS_PER_PAYLOAD` for each build preset (`include/{mainnet,minimal}/preset.inc`). -/
def maxWithdrawalsPerPayload : Preset → Nat
  | .mainnet => 16
  | .minimal => 4

/-- Stride of one `Withdrawal` entry in memory (`Withdrawal__mem = 48` bytes). -/
def withdrawalStride : Nat := 48

/-- Total accessible byte span of a `Withdrawals` list value with `listCount m w` entries. -/
def withdrawalsBytes (m : Memory) (w : Nat) : Nat :=
  24 + listCount m w * withdrawalStride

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

/-- Read entry `i` of a `Withdrawals` list at `w` into `EthLib.Consensus.Withdrawal`. -/
def withdrawalAt (m : Memory) (w i : Nat) : EthLib.Consensus.Withdrawal where
  index := UInt64.ofNat (u64At m (w + 24 + i * withdrawalStride))
  validatorIndex := UInt64.ofNat (u64At m (w + 24 + i * withdrawalStride + 8))
  address := Vector.ofFn fun j : Fin 20 => byteAt m (w + 24 + i * withdrawalStride + 16 + j.val)
  amount := UInt64.ofNat (u64At m (w + 24 + i * withdrawalStride + 40))

/-- Read the `Withdrawals` array at `w` from memory. -/
def withdrawalsAt (m : Memory) (w : Nat) : Array EthLib.Consensus.Withdrawal :=
  Array.ofFn fun i : Fin (listCount m w) => withdrawalAt m w i.val

/-- Construct an `EthLib.Consensus.BeaconState (toEthLibPreset p) .glamsterdam` from
memory at `a`, carrying `nextWithdrawalIndex` from `a + nextWithdrawalIndexOffset p fk`. -/
def stateAt (p : Preset) (fk : Fork) (m : Memory) (a : Nat) :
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
  validators := .ofData #[] (by cases p <;> decide)
  balances := ⟨#[], by cases p <;> decide⟩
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
  nextWithdrawalIndex := fun _ => UInt64.ofNat (u64At m (a + nextWithdrawalIndexOffset p fk))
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
  builderPendingPayments := fun _ =>
    .ofVector (Vector.replicate _ EthLib.Consensus.BuilderPendingPayment.empty)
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

private theorem stateAt_nextWithdrawalIndex (p : Preset) (fk : Fork) (m : Memory) (a : Nat)
    (h : EthLib.Base.Fork.shapella ≤ EthLib.Base.Fork.glamsterdam) :
    (stateAt p fk m a).nextWithdrawalIndex h =
      UInt64.ofNat (u64At m (a + nextWithdrawalIndexOffset p fk)) := rfl

/-- EthLib reference next withdrawal index from `EthLib.Consensus.updateNextWithdrawalIndex`. -/
def expectedNextWithdrawalIndex (m : Memory) (a : Args) :
    Except EthLib.Consensus.AccessorError Nat :=
  (EthLib.Consensus.updateNextWithdrawalIndex (stateAt a.preset a.fork m a.state)
    (withdrawalsAt m a.withdrawals)).map fun st' =>
      (st'.nextWithdrawalIndex (by decide : EthLib.Base.Fork.shapella ≤ EthLib.Base.Fork.glamsterdam)).toNat

private theorem updateNextWithdrawalIndex_map_eq {pr : EthLib.Consensus.Preset} {fk : EthLib.Base.Fork}
    (st : EthLib.Consensus.BeaconState pr fk) (ws : Array EthLib.Consensus.Withdrawal)
    (h : EthLib.Base.Fork.shapella ≤ fk) :
    (EthLib.Consensus.updateNextWithdrawalIndex st ws).map (fun st' => (st'.nextWithdrawalIndex h).toNat) =
      match ws.back? with
      | some last => (EthLib.Consensus.liftArith (EthLib.Base.Uint64.addChecked last.index 1)).map UInt64.toNat
      | none => .ok (st.nextWithdrawalIndex h).toNat := by
  unfold EthLib.Consensus.updateNextWithdrawalIndex
  cases hback : ws.back? with
  | none => rfl
  | some last =>
    dsimp only
    cases hx : EthLib.Consensus.liftArith (EthLib.Base.Uint64.addChecked last.index 1) <;>
      simp [bind, Except.bind, pure, Except.pure, Except.map]

private theorem back?_ofFn {α : Type} (f : Nat → α) (n : Nat) (h : 0 < n) :
    (Array.ofFn fun i : Fin n => f i.val).back? = some (f (n - 1)) := by
  rw [Array.back?]
  have hsz : (Array.ofFn fun i : Fin n => f i.val).size = n := Array.size_ofFn
  have hlt : (Array.ofFn fun i : Fin n => f i.val).size - 1 <
      (Array.ofFn fun i : Fin n => f i.val).size := by rw [hsz]; omega
  rw [Array.getElem?_eq_getElem hlt]
  simp only [Array.getElem_ofFn, hsz]

private theorem addChecked_one_eq (x : Nat) (hx : x < 2 ^ 64) (h1 : x + 1 < 2 ^ 64) :
    (EthLib.Consensus.liftArith (EthLib.Base.Uint64.addChecked (UInt64.ofNat x) 1)).map
      UInt64.toNat = .ok (x + 1) := by
  have hxNat : (UInt64.ofNat x).toNat = x := UInt64.toNat_ofNat_of_lt' hx
  have hOne : (1 : UInt64).toNat = 1 := rfl
  have hsum : (UInt64.ofNat x).toNat + (1 : UInt64).toNat < 2 ^ 64 := by
    rw [hxNat, hOne]; exact h1
  have hadd : EthLib.Base.Uint64.addChecked (UInt64.ofNat x) 1 = .ok (UInt64.ofNat x + 1) := by
    unfold EthLib.Base.Uint64.addChecked
    simp only [hsum, ↓reduceIte]
  unfold EthLib.Consensus.liftArith
  rw [hadd]
  simp only [Except.map, Except.mapError]
  rw [UInt64.toNat_add, hxNat, hOne, Nat.mod_eq_of_lt h1]

theorem expectedNextWithdrawalIndex_zero {m : Memory} {a : Args}
    (hz : listCount m a.withdrawals = 0) :
    expectedNextWithdrawalIndex m a =
      .ok (u64At m (a.state + nextWithdrawalIndexOffset a.preset a.fork)) := by
  have hws : withdrawalsAt m a.withdrawals = #[] := by
    unfold withdrawalsAt
    rw [hz]
    rfl
  have hlt : u64At m (a.state + nextWithdrawalIndexOffset a.preset a.fork) < 2 ^ 64 := u64At_lt m _
  unfold expectedNextWithdrawalIndex
  rw [updateNextWithdrawalIndex_map_eq, hws]
  have hback : (#[] : Array EthLib.Consensus.Withdrawal).back? = none := rfl
  rw [hback, stateAt_nextWithdrawalIndex, UInt64.toNat_ofNat_of_lt' hlt]

theorem expectedNextWithdrawalIndex_pos {m : Memory} {a : Args}
    (hpos : 0 < listCount m a.withdrawals)
    (hnoOv : u64At m (a.withdrawals + 24 + (listCount m a.withdrawals - 1) * withdrawalStride) + 1 < 2 ^ 64) :
    expectedNextWithdrawalIndex m a =
      .ok (u64At m (a.withdrawals + 24 + (listCount m a.withdrawals - 1) * withdrawalStride) + 1) := by
  have hback : (withdrawalsAt m a.withdrawals).back? =
      some (withdrawalAt m a.withdrawals (listCount m a.withdrawals - 1)) :=
    back?_ofFn (withdrawalAt m a.withdrawals) (listCount m a.withdrawals) hpos
  unfold expectedNextWithdrawalIndex
  rw [updateNextWithdrawalIndex_map_eq, hback]
  dsimp only
  exact addChecked_one_eq _ (u64At_lt m _) hnoOv

/-- Caller must:
- `a.fork` is in `capella..gloas`.
- `state` is an 8-byte aligned, non-wrapping `BeaconState` buffer of at least
  `beaconStateMinBytes a.preset a.fork` bytes.
- `withdrawals` is an 8-byte aligned, non-wrapping `Withdrawals` value with
  `listCount m a.withdrawals ≤ maxWithdrawalsPerPayload a.preset`.
- `state` and `withdrawals` are byte-disjoint.
- When `0 < listCount m a.withdrawals`, the last withdrawal's `index` is `< 2^64 - 1`
  so `EthLib.Consensus.updateNextWithdrawalIndex` does not overflow. -/
def entry (m : Memory) (a : Args) : Prop :=
  isSupportedFork a.fork = true ∧
  a.state % 8 = 0 ∧ Fits a.state (beaconStateMinBytes a.preset a.fork) ∧
  a.withdrawals % 8 = 0 ∧
  listCount m a.withdrawals ≤ maxWithdrawalsPerPayload a.preset ∧
  Fits a.withdrawals (withdrawalsBytes m a.withdrawals) ∧
  Apart a.state (beaconStateMinBytes a.preset a.fork) a.withdrawals (withdrawalsBytes m a.withdrawals) ∧
  (0 < listCount m a.withdrawals →
    u64At m (a.withdrawals + 24 + (listCount m a.withdrawals - 1) * withdrawalStride) + 1 < 2 ^ 64)

/-- Declared readable footprint: the `withdrawals` header and active entries. -/
def readable (m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.withdrawals (withdrawalsBytes m a.withdrawals) p

/-- Declared writable (and portable `state`) footprint: the `state` fixed prefix. -/
def writable (_m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.state (beaconStateMinBytes a.preset a.fork) p

/-- Reference behaviour: always returns `LANTERN_OK` (`0`), updates
`state.next_withdrawal_index` to match `EthLib.Consensus.updateNextWithdrawalIndex`,
and preserves all other bytes in `state`. -/
def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧
  let off := nextWithdrawalIndexOffset a.preset a.fork
  (∃ nextIdx, expectedNextWithdrawalIndex m a = .ok nextIdx ∧
    HoldsU64 m' (a.state + off) nextIdx) ∧
  (∀ i, i < beaconStateMinBytes a.preset a.fork →
    ¬(off ≤ i ∧ i < off + 8) → m' (addr (a.state + i)) = m (addr (a.state + i)))

/-- Function contract for `lantern_update_next_withdrawal_index` (`ARCHITECTURE.md` section 8). -/
def spec : Spec Args where
  name := "lantern_update_next_withdrawal_index"
  entry := entry
  readable := readable
  writable := writable
  state := writable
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

end Lantern.Reference.UpdateNextWithdrawalIndex
