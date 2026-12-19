import EthLib.Consensus.Transition.Upgrade
import LanternReference.GetIndexForNewBuilder
import EthLib.Consensus.Transition.Genesis

open EthLib.Consensus EthLib.Base EthLib.Serialization.Ssz

open Lantern.Reference.GetIndexForNewBuilder (toEthLibPreset)

private inductive Era where
  | electra | fulu | gloas

private def era : Era → Fork
  | .electra => .pectra
  | .fulu => .fusaka
  | .gloas => .glamsterdam

private def base (p : Lantern.Models.Preset) (k : Era) : BeaconState (toEthLibPreset p) (era k) where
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
  previousEpochAttestations := fun h => absurd h (by cases k <;> decide)
  currentEpochAttestations := fun h => absurd h (by cases k <;> decide)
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

private def verify (model : Lantern.Models.Preset) (k : Era) (rows : List String) : IO Unit := do
  let p := Lantern.Reference.GetIndexForNewBuilder.toEthLibPreset model
  let initial := base model k
  for (row,i) in rows.zipIdx do
    let some fields := (row.splitOn ",").mapM String.toNat? | throw (IO.userError "bad vector")
    if fields.length != 51 || fields.any (· >= 2^64) then throw (IO.userError "invalid u64 vector")
    let t := fields.toArray
    let address := fun (j : Nat) => Vector.ofFn fun k : Fin 20 => (t[7]!+17*j+k.val).toUInt8
    let items : Array Validator := (Array.range t[0]!).map fun j =>
      let flag := (t[7]!+j)%4
      let cap := if flag == 2 then 2048000000000 else 32000000000
      let credentials := Vector.ofFn fun i : Fin 32 =>
        if i.val == 0 then flag.toUInt8 else if i.val < 12 then 0 else (t[7]!+17*j+(i.val-12)).toUInt8
      ⟨⟨Vector.replicate 48 0⟩,credentials,(if j%5 == 0 then 0 else cap).toUInt64,false,
       0,0,(if j%7 == 0 then 0 else 18446744073709551615),0⟩
    let some ⟨bound⟩ := (if h : withinBound (forkLimit .glamsterdam (era k) p.VALIDATOR_REGISTRY_LIMIT.toNat none) items.size = true then some (PLift.up h) else none) | throw (IO.userError "too many rows")
    let queue : Array PendingPartialWithdrawal := (Array.range t[11]!).map fun j =>
      ⟨(if t[9]! == 1 then t[1]! else t[1]!+j).toUInt64,
       (t[12]!+j).toUInt64, (t[6]!+j%4).toUInt64⟩
    let some ⟨room⟩ := (if h : withinBound (forkLimit .glamsterdam (era k)
        p.PENDING_PARTIAL_WITHDRAWALS_LIMIT.toNat none) queue.size = true then some (PLift.up h)
        else none) | throw (IO.userError "pending list exceeds bound")
    let state := { initial with
      slot := t[4]!.toUInt64
      validators := .ofData items bound
      balances := ⟨Array.ofFn fun j : Fin items.size => (t[5]!+3*j.val).toUInt64, by simpa using bound⟩
      pendingPartialWithdrawals := fun _ => ⟨queue,room⟩ }
    let prior : Array Withdrawal := (Array.range t[2]!).map fun j =>
      let index := if t[9]! == 1 then t[1]! else t[1]!+j
      ⟨0,index.toUInt64,Vector.replicate 20 0,t[8]!.toUInt64⟩
    let pos := if p.MAX_WITHDRAWALS_PER_PAYLOAD == 16 then 13 else 32
    let error := IO.userError s!"ETHLIB mismatch at row {i}"
    match getPendingPartialWithdrawals state (by cases k <;> decide) t[3]!.toUInt64 prior with
    | .error (.priorWithdrawalsAtLimit _ _) => if t[pos]! != 13 then throw error
    | .error (.accessor (.arith (.underflow _ _)))
    | .error (.accessor (.arith .overflow)) => if t[pos]! != 4 then throw error
    | .error (.accessor (.indexOutOfRange _)) => if t[pos]! != 31 then throw error
    | .error _ => throw error
    | .ok (ws,next,n) =>
      if t[pos]! != 0 || n != t[pos+1]! || ws.size != t[pos+2]! || next.toNat != t[3]!+ws.size then throw error
      for j in [:ws.size] do
        let some w := ws[j]? | throw error
        let validator := t[pos+3+2*j]!
        if w.index.toNat != t[3]!+j || w.validatorIndex.toNat != validator ||
           w.address != address validator || w.amount.toNat != t[pos+4+2*j]! then throw error

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected CSV file")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· != "")
  if rows.length != 128 then throw (IO.userError "wrong vector count")
  for k in [Era.electra,.fulu,.gloas] do
    verify .mainnet k rows
    verify .minimal k rows
  IO.println "checked 768 ETHLIB pending partial withdrawal cases"
  return 0
