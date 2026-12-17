import LanternReference.GetMatchingHeadAttestations

open Lantern.Models Lantern.Reference Lantern.Reference.GetMatchingHeadAttestations
open EthLib.Consensus (PendingAttestation getMatchingHeadAttestations)

private def record (p : Preset) (bits offset miss whenSlot wrong root : Nat) : PendingAttestation (toEthLibPreset p) where
  aggregationBits := ⟨Array.replicate (min bits 2048) false,
    by rw [Array.size_replicate];exact Nat.le_trans (Nat.min_le_right ..) (by cases p <;> decide)⟩
  data := ⟨whenSlot.toUInt64, 0, Vector.ofFn (fun j =>
    let byte := if whenSlot % (toEthLibPreset p).SLOTS_PER_HISTORICAL_ROOT.toNat = root then (j.val+1).toUInt8 else 0
    if j.val+1 = 8*wrong then 255 else byte), ⟨0, Vector.replicate 32 0⟩, ⟨0, Vector.ofFn fun i => if i.val + 1 = 8*miss then 0 else (i.val+1).toUInt8⟩⟩
  inclusionDelay := 1
  proposerIndex := offset.toUInt64

private def stateAt (p : Preset) (slot : UInt64) (atRoot : Nat) (old cur : Array (PendingAttestation (toEthLibPreset p)))
    (ho : old.size ≤ 16) (hc : cur.size ≤ 16) : EthLib.Consensus.BeaconState (toEthLibPreset p) .phase0 where
  genesisTime := 0
  genesisValidatorsRoot := Vector.replicate 32 0
  slot := slot
  forkVersions := ⟨Vector.replicate 4 0, Vector.replicate 4 0, 0⟩
  latestBlockHeader := ⟨0, 0, Vector.replicate 32 0, Vector.replicate 32 0, Vector.replicate 32 0⟩
  blockRoots := .ofVector (Vector.ofFn fun i =>
    if i.val = atRoot then Vector.ofFn (fun j => (j.val+1).toUInt8) else Vector.replicate 32 0)
  stateRoots := .ofVector (Vector.replicate _ (Vector.replicate 32 0))
  historicalRoots := ⟨#[], by simp⟩
  eth1Data := fun _ => ⟨Vector.replicate 32 0, 0, Vector.replicate 32 0⟩
  eth1DataVotes := fun _ => ⟨#[], by simp⟩
  eth1DepositIndex := fun _ => 0
  validators := .ofData #[] (by cases p <;> decide)
  balances := ⟨#[], by cases p <;> decide⟩
  randaoMixes := .ofVector (Vector.replicate _ (Vector.replicate 32 0))
  slashings := .ofVector (Vector.replicate _ 0)
  previousEpochAttestations := fun _ => ⟨old, Nat.le_trans ho (by cases p <;> decide)⟩
  currentEpochAttestations := fun _ => ⟨cur, Nat.le_trans hc (by cases p <;> decide)⟩
  previousEpochParticipation := fun _ => ⟨#[], by cases p <;> decide⟩
  currentEpochParticipation := fun _ => ⟨#[], by cases p <;> decide⟩
  justificationBits := ⟨Vector.replicate _ false⟩
  previousJustifiedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  currentJustifiedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  finalizedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  inactivityScores := fun _ => ⟨#[], by cases p <;> decide⟩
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
  pendingDeposits := fun _ => ⟨#[], by cases p <;> decide⟩
  pendingPartialWithdrawals := fun _ => ⟨#[], by cases p <;> decide⟩
  pendingConsolidations := fun _ => ⟨#[], by cases p <;> decide⟩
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
      slot := slot
      value := 0
      executionPayment := 0
      blobKzgCommitments := ⟨#[], by cases p <;> decide⟩
      executionRequestsRoot := Vector.replicate 32 0
      inclusionListBits := fun h => absurd h (by decide) }
  payloadExpectedWithdrawals := fun _ => ⟨#[], by cases p <;> decide⟩
  ptcWindow := fun _ => .ofVector (Vector.replicate _ (Vector.replicate _ 0))


def main (args : List String) : IO UInt32 := do
  let [path] := args | return 2
  let rows := (← IO.FS.readFile path).trimAscii.toString.splitOn "\n"
  if rows.length != 1536 then throw (IO.userError "case count")
  for row in rows do

    let some (slots::slot::epoch::old::cur::room::status::count::words) :=
      (row.splitOn ",").mapM String.toNat? | return 2
    let p := if slots == 8 then Preset.minimal else Preset.mainnet
    if (toEthLibPreset p).SLOTS_PER_EPOCH.toNat != slots || words.length != 4*(old+cur)+count then return 2
    let atRoot := epoch * slots % (toEthLibPreset p).SLOTS_PER_HISTORICAL_ROOT.toNat
    let mut pos := NodeBuilders.fixedBytes p .phase0
    let mut items := #[]
    for n in words.take (old+cur) do
      if n > 2048 then return 2
      items := items.push (record p n pos (words[old+cur+items.size]?.getD 0)
        (words[2*(old+cur)+items.size]?.getD 0) (words[3*(old+cur)+items.size]?.getD 0) atRoot)
      pos := pos + 168 + 8*((n+63)/64)
    let past := items.extract 0 old
    let present := items.extract old (old+cur)
    if h : past.size ≤ 16 ∧ present.size ≤ 16 then
      let st := stateAt p slot.toUInt64 atRoot past present h.1 h.2
      let source := EthLib.Consensus.getMatchingSourceAttestations st before epoch.toUInt64
      let checkError : Nat → IO Unit := fun expected => do
        if status != expected then throw (IO.userError "wrong status or output count")
      match source with
      | .error (.accessor (.epochNotRecent ..)) => checkError 3
      | .error _ => throw (IO.userError "unexpected epoch error")
      | .ok src =>
        if room < 24+8*src.size then checkError 1
        else
          match getMatchingHeadAttestations st before epoch.toUInt64 with
          | .ok xs =>
            if xs.map (fun r => r.proposerIndex.toNat) != (words.drop (4*(old+cur))).toArray ||
                status != 0 then throw (IO.userError "wrong offsets")
          | .error (.accessor (.arith .overflow)) => checkError 4
          | .error (.accessor (.slotOutOfRange ..)) => checkError 2
          | .error _ => throw (IO.userError "unexpected ETHLIB error")
    else return 2
  IO.println "checked 1536 ETHLIB matching head lists"
  return 0
