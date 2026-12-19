import EthLib.Consensus.Transition.EpochJustification
import EthLib.Consensus.Transition.Upgrade
import EthLib.Consensus.Transition.Genesis
import LanternReference.GetIndexForNewBuilder
import LanternReference.GetBlockRootAtSlot

namespace Lantern.Reference.WeighJustificationAndFinalization

open Lantern.Contract Lantern.Models
open EthLib.Consensus (Checkpoint weighJustificationAndFinalization)
open Lantern.Reference.GetIndexForNewBuilder (toEthLibPreset)
open EthLib.Base (Fork)
open EthLib.Serialization.Ssz (withinBound)

inductive Era where
  | phase0 | altair | bellatrix | capella | deneb | electra | fulu | gloas

def era : Era → EthLib.Base.Fork
  | .phase0 => .phase0
  | .altair => .altair
  | .bellatrix => .bellatrix
  | .capella => .shapella
  | .deneb => .dencun
  | .electra => .pectra
  | .fulu => .fusaka
  | .gloas => .glamsterdam

def base (p : Lantern.Models.Preset) (k : Era) : EthLib.Consensus.BeaconState (toEthLibPreset p) (era k) where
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


structure Args where
  preset : Preset
  fork : Era
  state : Nat
  totalPtr : Nat
  prevPtr : Nat
  currPtr : Nat
  out : Nat
  extent : Nat
  total : UInt64
  left : UInt64
  right : UInt64
  slot : UInt64
  words : Nat → UInt64
  roots : Nat → Nat → UInt64

def argsList (a : Args) := [a.state,a.totalPtr,a.prevPtr,a.currPtr,a.out]
def offset : Preset → Nat
  | .mainnet => 0x290168
  | .minimal => 0x1b68
def header (a : Args) := a.state + offset a.preset
def cell (a : Args) (j : Nat) := header a + 8*j
def table (a : Args) (i k : Nat) := a.state + 184 + 32*i + 8*k
def history (a : Args) := GetBlockRootAtSlot.slotsPerHistoricalRoot a.preset
def slots (a : Args) := GetIndexForNewBuilder.slotsPerEpoch a.preset
def current (a : Args) := a.slot.toNat / slots a
def previous (a : Args) := current a - 1
def Readable (a : Args) (q : Address) :=
  Within a.state a.extent q ∨ Within a.totalPtr 8 q ∨ Within a.prevPtr 8 q ∨ Within a.currPtr 8 q
def Writable (a : Args) (q : Address) :=
  Within a.out 8 q ∨ Within (header a) 128 q

structure Entry (m : Memory) (a : Args) : Prop where
  stateFit : Fits a.state a.extent
  totalFit : Fits a.totalPtr 8
  prevFit : Fits a.prevPtr 8
  currFit : Fits a.currPtr 8
  outFit : Fits a.out 8
  stateAligned : a.state%8 = 0
  totalAligned : a.totalPtr%8 = 0
  prevAligned : a.prevPtr%8 = 0
  currAligned : a.currPtr%8 = 0
  outAligned : a.out%8 = 0
  stateOut : Apart a.state a.extent a.out 8
  stateTotal : Apart a.state a.extent a.totalPtr 8
  statePrev : Apart a.state a.extent a.prevPtr 8
  stateCurr : Apart a.state a.extent a.currPtr 8
  outTotal : Apart a.out 8 a.totalPtr 8
  outPrev : Apart a.out 8 a.prevPtr 8
  outCurr : Apart a.out 8 a.currPtr 8
  extent : u64At m a.state = a.extent
  fixed : offset a.preset + 128 ≤ a.extent
  total : u64At m a.totalPtr = a.total.toNat
  left : u64At m a.prevPtr = a.left.toNat
  right : u64At m a.currPtr = a.right.toNat
  slot : u64At m (a.state+48) = a.slot.toNat
  words : ∀ j, j < 16 → u64At m (cell a j) = (a.words j).toNat
  roots : ∀ i, i < history a → ∀ k, k < 4 → u64At m (table a i k) = (a.roots i k).toNat

/-- Each root is four little-endian words. The seven padding bytes after the
    justification bitvector are ignored on input and cleared on success. -/
def digest (w : Nat → UInt64) : EthLib.Consensus.Root :=
  Vector.ofFn fun j => ((w (j.val/8)).toNat >>> (8*(j.val%8))).toUInt8

def checkpoint (w : Nat → UInt64) (j : Nat) : Checkpoint :=
  ⟨w j,digest (fun k => w (j+1+k))⟩
def flags (n : Nat) : Vector Bool EthLib.Consensus.JUSTIFICATION_BITS_LENGTH.toNat :=
  Vector.ofFn fun j => n.testBit j.val
abbrev StateAt (a : Args) :=
  EthLib.Consensus.BeaconState (toEthLibPreset a.preset) (era a.fork)
def initial (a : Args) : StateAt a :=
  { base a.preset a.fork with
    slot := a.slot
    blockRoots := .ofVector (Vector.ofFn fun i => digest (a.roots i.val))
    justificationBits := ⟨flags (a.words 0).toNat⟩
    previousJustifiedCheckpoint := checkpoint a.words 1
    currentJustifiedCheckpoint := checkpoint a.words 6
    finalizedCheckpoint := checkpoint a.words 11 }
def ref (a : Args) := weighJustificationAndFinalization (initial a) a.total a.left a.right

def Success (a : Args) (w : Nat → UInt64) :=
  ∃ s, ref a = .ok s ∧ (w 0).toNat < 16 ∧ s.justificationBits.bits = flags (w 0).toNat ∧
    s.previousJustifiedCheckpoint = checkpoint w 1 ∧
    s.currentJustifiedCheckpoint = checkpoint w 6 ∧
    s.finalizedCheckpoint = checkpoint w 11

def Failure (a : Args) (n : Nat) :=
  (n = 4 ∧ ref a = .error (.accessor (.arith .overflow))) ∨
  (n = 2 ∧ ∃ first, ref a = .error (.accessor (.slotOutOfRange first a.slot)))

def Result (m : Memory) (a : Args) (st : Nat) (b : Memory) :=
  st = 0 ∧ ((HoldsU64 b a.out 0 ∧ ∃ w : Nat → UInt64,
    (∀ j, j < 16 → u64At b (cell a j) = (w j).toNat) ∧ Success a w) ∨
    (∃ n, HoldsU64 b a.out n ∧ Failure a n ∧ ∀ p, Within a.state a.extent p → b p = m p))

def spec : Spec Args where
  name := "lantern_weigh_justification_and_finalization"
  entry := Entry
  readable := fun _ a => Readable a
  writable := fun _ a => Writable a
  state := fun _ a => Within a.state a.extent
  resourceFootprint := fun _ _ _ => False
  result := Result
  sufficient := fun _ _ => True
  secret := fun _ _ _ => False
  callees := []
  effects := fun _ _ _ es => es = []
  stackBound
    | .x86_64, _, _ => 8
    | _, _, _ => 0

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a st b _ _ res
  change Result m a st b at res
  rw [res.1]
  decide

end Lantern.Reference.WeighJustificationAndFinalization
