import LanternReference.AppendPendingDeposit
import EthLib.Consensus.Transition.Withdrawals

open Lantern.Models Lantern.Reference Lantern.Reference.AppendPendingDeposit
open EthLib.Serialization.Ssz
open EthLib.Consensus (PendingDeposit PendingDeposits appendWithinLimit)

private def builder (balance : UInt64) : EthLib.Consensus.Builder where
  pubkey := ⟨Vector.replicate 48 0⟩
  version := 0
  executionAddress := Vector.replicate 20 0
  balance := balance
  depositEpoch := 0
  withdrawableEpoch := 0

private def stateAt (p : Preset) (fk : Fork) (era : .shapella ≤ forkToEthLib fk)
    (v0 v1 b0 b1 : UInt64) :
    EthLib.Consensus.BeaconState (NodePending.toEthLibPreset p) (forkToEthLib fk) where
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
  validators := .ofData (#[]) (by cases fk <;> cases p <;> decide)
  balances := ⟨#[v0,v1], by cases fk <;> cases p <;> simp <;> decide⟩
  randaoMixes := .ofVector (Vector.replicate _ (Vector.replicate 32 0))
  slashings := .ofVector (Vector.replicate _ 0)
  previousEpochAttestations := fun h => absurd (Nat.lt_of_le_of_lt era h) (by decide)
  currentEpochAttestations := fun h => absurd (Nat.lt_of_le_of_lt era h) (by decide)
  previousEpochParticipation := fun _ => ⟨#[], by cases fk <;> cases p <;> decide⟩
  currentEpochParticipation := fun _ => ⟨#[], by cases fk <;> cases p <;> decide⟩
  justificationBits := ⟨Vector.replicate _ false⟩
  previousJustifiedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  currentJustifiedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  finalizedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  inactivityScores := fun _ => ⟨#[], by cases fk <;> cases p <;> decide⟩
  currentSyncCommittee := fun _ => .of (EthLib.Consensus.SyncCommittee.empty _)
  nextSyncCommittee := fun _ => .of (EthLib.Consensus.SyncCommittee.empty _)
  latestExecutionPayloadHeader := fun _ => .empty _ _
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
  pendingDeposits := fun _ => ⟨#[], by cases fk <;> cases p <;> decide⟩
  pendingPartialWithdrawals := fun _ => ⟨#[], by cases fk <;> cases p <;> decide⟩
  pendingConsolidations := fun _ => ⟨#[], by cases fk <;> cases p <;> decide⟩
  proposerLookahead := fun _ => Vector.replicate _ 0
  builders := fun _ => ⟨#[builder b0,builder b1]⟩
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
      blobKzgCommitments := ⟨#[], by cases fk <;> cases p <;> decide⟩
      executionRequestsRoot := Vector.replicate 32 0
      inclusionListBits := fun h => absurd h (by cases fk <;> decide) }
  payloadExpectedWithdrawals := fun _ => ⟨#[], by cases fk <;> cases p <;> decide⟩
  ptcWindow := fun _ => .ofVector (Vector.replicate _ (Vector.replicate _ 0))


private def check (p : Preset) (fk : Fork) (era : .shapella ≤ forkToEthLib fk)
    (n status v0 v1 b0 b1 x y z w : Nat) (items : Array Nat) : IO Unit := do
  let st := stateAt p fk era v0.toUInt64 v1.toUInt64 b0.toUInt64 b1.toUInt64
  let ws := Array.ofFn fun i : Fin n =>
    EthLib.Consensus.Withdrawal.mk i.val.toUInt64 items[2*i.val]!.toUInt64
      (Vector.replicate 20 0) items[2*i.val+1]!.toUInt64
  match EthLib.Consensus.applyWithdrawals st ws with
  | .error _ =>
    if status != 31 || [x,y,z,w] != [v0,v1,b0,b1] then throw (IO.userError "rollback")
  | .ok final =>
    if status != 0 || final.balances.data.map UInt64.toNat != #[x,y] then
      throw (IO.userError "incorrect validator balance")
    if h : .glamsterdam ≤ forkToEthLib fk then
      if (final.builders h).data.map (fun b => b.balance.toNat) != #[z,w] then
        throw (IO.userError "incorrect builder balance")
    else if [z,w] != [b0,b1] then throw (IO.userError "unexpected builder")

def main (args : List String) : IO UInt32 := do
  let [path] := args | return 2
  let rows := (← IO.FS.readFile path).trimAscii.toString.splitOn "\n"
  if rows.length != 2120 then throw (IO.userError "case count")
  for row in rows do
    let some (limit::k::n::status::v0::v1::b0::b1::x::y::z::w::items) :=
      (row.splitOn ",").mapM String.toNat? | throw (IO.userError "bad row")
    let p := if limit == 4 then Preset.minimal else Preset.mainnet
    if limit != (NodePending.toEthLibPreset p).MAX_WITHDRAWALS_PER_PAYLOAD.toNat ||
        n > limit || items.length != 2*n then throw (IO.userError "size")
    let some fk := [Fork.capella,.deneb,.electra,.fulu,.gloas][k-3]? | return 2
    if h : .shapella ≤ forkToEthLib fk then
      check p fk h n status v0 v1 b0 b1 x y z w items.toArray
    else return 2
  IO.println "checked 2120 ETHLIB withdrawal transitions"
  return 0
