import LanternReference.GetValidatorFromDeposit
import EthLib.Consensus.Transition.Genesis

open EthLib.Consensus EthLib.Base EthLib.Serialization.Ssz
open Lantern.Reference.GetMaxEffectiveBalance (toEthLibPreset)
open Lantern.Reference (forkToEthLib)

private def base (p : Lantern.Models.Preset) (k : Lantern.Models.Fork) : BeaconState (toEthLibPreset p) (forkToEthLib k) where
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
  validators := .ofData #[] (by cases k <;> cases p <;> decide)
  balances := ⟨#[], by cases k <;> cases p <;> decide⟩
  randaoMixes := .ofVector (Vector.replicate _ (Vector.replicate 32 0))
  slashings := .ofVector (Vector.replicate _ 0)
  previousEpochAttestations := fun _ => ⟨#[], by simp⟩
  currentEpochAttestations := fun _ => ⟨#[], by simp⟩
  previousEpochParticipation := fun _ => ⟨#[], by cases k <;> cases p <;> decide⟩
  currentEpochParticipation := fun _ => ⟨#[], by cases k <;> cases p <;> decide⟩
  justificationBits := ⟨Vector.replicate _ false⟩
  previousJustifiedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  currentJustifiedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  finalizedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  inactivityScores := fun _ => ⟨#[], by cases k <;> cases p <;> decide⟩
  currentSyncCommittee := fun _ => .of (EthLib.Consensus.SyncCommittee.empty _)
  nextSyncCommittee := fun _ => .of (EthLib.Consensus.SyncCommittee.empty _)
  latestExecutionPayloadHeader := fun _ =>
    ⟨Vector.replicate _ 0,Vector.replicate _ 0,Vector.replicate _ 0,Vector.replicate _ 0,
     Vector.replicate _ 0,Vector.replicate _ 0,0,0,0,0,⟨#[], Nat.zero_le _⟩,0,
     Vector.replicate _ 0,Vector.replicate _ 0,fun _ => Vector.replicate _ 0,fun _ => 0,fun _ => 0⟩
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
  pendingDeposits := fun _ => ⟨#[], by cases k <;> cases p <;> decide⟩
  pendingPartialWithdrawals := fun _ => ⟨#[], by cases k <;> cases p <;> decide⟩
  pendingConsolidations := fun _ => ⟨#[], by cases k <;> cases p <;> decide⟩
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
      blobKzgCommitments := ⟨#[], by cases k <;> cases p <;> decide⟩
      executionRequestsRoot := Vector.replicate 32 0
      inclusionListBits := fun h => absurd h (by cases k <;> decide) }
  payloadExpectedWithdrawals := fun _ => ⟨#[], by cases k <;> cases p <;> decide⟩
  ptcWindow := fun _ => .ofVector (Vector.replicate _ (Vector.replicate _ 0))


private def check (p : Lantern.Models.Preset) (k : Lantern.Models.Fork)
    (rows : Array String) : IO Unit := do
  let initial := base p k
  let fork := forkToEthLib k
  let preset := toEthLibPreset p
  for line in rows do
    let [some n, some mode, some amount, some tag, some seed, some standard, some modern] :=
      (line.splitOn ",").map String.toNat? | throw (IO.userError line)
    if mode ≥ 8 || amount ≥ 2^64 || tag ≥ 256 || seed ≥ 256 then throw (IO.userError line)
    if hn : n ≤ 31 then
      let key : EthLib.Cryptography.Bls.BLSPubkey := ⟨Vector.ofFn fun i => UInt8.ofNat (seed + 31*i.val)⟩
      let cred : Vector UInt8 32 := Vector.ofFn fun i =>
        UInt8.ofNat (if i.val = 0 then tag else seed + 17*i.val)
      let v := getValidatorFromDeposit preset fork key cred amount.toUInt64
      let old := Array.replicate n { v with slashed := true }
      let money := Array.replicate n (13 : UInt64)
      let prev := Array.replicate n (5 : UInt8)
      let curr := Array.replicate n (7 : UInt8)
      let error := IO.userError line
      have room : withinBound (forkLimit .glamsterdam fork preset.VALIDATOR_REGISTRY_LIMIT.toNat none) n :=
        withinBound_forkLimit_none fun _ => Nat.le_trans hn (by cases p <;> decide)
      let state := { initial with
        validators := .ofData old (by simpa [old] using room)
        balances := ⟨money, by simpa [money] using room⟩
        previousEpochParticipation := fun _ => ⟨prev, by simpa [prev] using room⟩
        currentEpochParticipation := fun _ => ⟨curr, by simpa [curr] using room⟩
        inactivityScores := fun _ => ⟨money, by simpa [money] using room⟩ }
      let .ok next := addValidatorToRegistry state key cred amount.toUInt64 | throw error
      if next.validators.data != old.push v || next.balances.data != money.push amount.toUInt64 ||
          v.effectiveBalance.toNat != (if .pectra ≤ fork then modern else standard) then throw error
      if h : .altair ≤ fork then
        if (next.previousEpochParticipation h).data != prev.push 0 ||
            (next.currentEpochParticipation h).data != curr.push 0 ||
            (next.inactivityScores h).data != money.push 0 then throw error
    else throw (IO.userError line)

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected CSV")
  let rows ← IO.FS.lines path
  unless rows.size == 128 do throw (IO.userError "wrong case count")
  for p in [Lantern.Models.Preset.mainnet,.minimal] do
    for k in [Lantern.Models.Fork.phase0,.altair,.bellatrix,.capella,.deneb,.electra,.fulu,.gloas] do
      check p k rows
  IO.println "checked 2048 ETHLIB registry appends"
