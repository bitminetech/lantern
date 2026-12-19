import EthLib.Consensus.Transition.BuilderRequests
import LanternReference.GetTotalActiveBalance
import LanternReference.ComputeEpochAtSlot
import LanternReference.IsActiveBuilder
import LanternReference.GetPendingBalanceToWithdrawForBuilder
import LanternReference.InitiateBuilderExit

namespace Lantern.Reference.ProcessBuilderExitRequest

open Lantern.Contract Lantern.Models
open EthLib.Consensus (Builder BuilderExitRequest BuilderPendingPayment BuilderPendingWithdrawal
  processBuilderExitRequest BeaconState Config)

structure Args where
  preset : Preset
  state : Nat
  request : Nat
  config : Nat
  scratch : Nat
  out : Nat
  extent : Nat
  capacity : Nat
  offset : Nat
  size : Nat
  start : Nat
  count : Nat
  slot : UInt64
  delay : UInt64
  finalized : UInt64
  builder : Nat → Builder
  query : BuilderExitRequest
  queue : Nat → BuilderPendingWithdrawal
  payment : Nat → BuilderPendingPayment

def argsList (a : Args) := [a.state,a.request,a.config,a.scratch,a.out]
def field (a : Args) := a.state + IsActiveBuilder.buildersOffset a.preset
def finalizedAt (a : Args) := a.state + IsActiveBuilder.finalizedCheckpointEpochOffset a.preset
def payBase (a : Args) := a.state + GetPendingBalanceToWithdrawForBuilder.builderPendingPaymentsOffset a.preset
def header (a : Args) := a.state + GetPendingBalanceToWithdrawForBuilder.builderPendingWithdrawalsOffset a.preset
def cfg (a : Args) := GetTotalActiveBalance.toEthLibPreset a.preset
def length (a : Args) := 2*(cfg a).SLOTS_PER_EPOCH.toNat
def record (a : Args) (i : Nat) := a.state + a.offset + 96*i
def row (a : Args) (pay : Bool) (j : Nat) :=
  if pay then payBase a + 56*j + 8 else a.state + a.start + 40*j
def item (a : Args) (pay : Bool) (j : Nat) :=
  if pay then (a.payment j).withdrawal else a.queue j

def Readable (a : Args) (q : Address) := Within a.state a.extent q ∨ Within a.request 68 q ∨
  Within a.config 1928 q
def Writable (a : Args) (q : Address) := Within a.state a.extent q ∨ Within a.out 8 q

def Bytes {n : Nat} (m : Memory) (p : Nat) (v : Vector UInt8 n) :=
  ∀ i (hi : i < n), byteAt m (p+i) = v[i]

structure Entry (m : Memory) (a : Args) : Prop where
  stateFit : Fits a.state a.extent
  requestFit : Fits a.request 68
  configFit : Fits a.config 1928
  scratchFit : Fits a.scratch a.capacity
  outFit : Fits a.out 8
  stateAligned : a.state%8 = 0
  requestAligned : a.request%4 = 0
  configAligned : a.config%8 = 0
  scratchAligned : a.scratch%8 = 0
  outAligned : a.out%8 = 0
  workConfig : Apart a.scratch a.capacity a.config 1928
  workRequest : Apart a.scratch a.capacity a.request 68
  workOut : Apart a.scratch a.capacity a.out 8
  stateOut : Apart a.state a.extent a.out 8
  stateConfig : Apart a.state a.extent a.config 1928
  outConfig : Apart a.out 8 a.config 1928
  stateRequest : Apart a.state a.extent a.request 68
  outRequest : Apart a.out 8 a.request 68
  stateScratch : Apart a.state a.extent a.scratch a.capacity
  extent : u64At m a.state = a.extent
  capacity : u64At m a.scratch = a.capacity
  scratchHeader : 8 ≤ a.capacity
  fixed : GetTotalActiveBalance.beaconStateFixedBytes a.preset .gloas ≤ a.offset
  aligned : a.offset%8 = 0
  alignedQueue : a.start%8 = 0
  rows : a.offset+96*a.size ≤ a.start
  fits : a.start+40*a.count ≤ a.extent
  offset : u64At m (field a) = a.offset
  size : u64At m (field a+8) = a.size
  start : u64At m (header a) = a.start
  count : u64At m (header a+8) = a.count
  slot : u64At m (a.state+48) = a.slot.toNat
  delay : u64At m (a.config+1312) = a.delay.toNat
  finalized : u64At m (finalizedAt a) = a.finalized.toNat
  key : Bytes m (a.request+20) a.query.pubkey.bytes
  source : Bytes m a.request a.query.sourceAddress
  keys : ∀ i, i < a.size → Bytes m (record a i) (a.builder i).pubkey.bytes
  addresses : ∀ i, i < a.size → Bytes m (record a i+49) (a.builder i).executionAddress
  deposits : ∀ i, i < a.size → u64At m (record a i+80) = (a.builder i).depositEpoch.toNat
  exits : ∀ i, i < a.size → u64At m (record a i+88) = (a.builder i).withdrawableEpoch.toNat
  queued : ∀ pay j, j < (if pay then length a else a.count) →
    u64At m (row a pay j+24) = (item a pay j).amount.toNat ∧
    u64At m (row a pay j+32) = (item a pay j).builderIndex.toNat

abbrev Pre (a : Args) := BeaconState (cfg a) .glamsterdam
def registry (a : Args) := Array.ofFn fun i : Fin a.size => a.builder i.val
def initial (a : Args) : Pre a :=
  { GetTotalActiveBalance.stateAt a.preset (fun _ => 0) a.state with
    slot := a.slot
    finalizedCheckpoint := ⟨a.finalized,Vector.replicate 32 0⟩
    builders := fun _ => ⟨registry a⟩
    builderPendingWithdrawals := fun _ => ⟨Array.ofFn fun i : Fin a.count => a.queue i.val⟩
    builderPendingPayments := fun _ => .ofVector (Vector.ofFn fun i => a.payment i.val) }
def config (a : Args) := { Config.mainnet with MIN_BUILDER_WITHDRAWABILITY_DELAY := a.delay }
def ref (a : Args) := processBuilderExitRequest (config a) (initial a) (by decide) a.query

inductive Outcome
  | unchanged
  | overflow
  | update (index epoch : Nat)
  deriving DecidableEq

def Agreement (a : Args) : Outcome → Prop
  | .unchanged => ref a = .ok (initial a)
  | .overflow => (∃ n, ref a = .error (.accessor (.balanceOverflow n))) ∨
      ref a = .error (.accessor (.arith .overflow))
  | .update i epoch => ∃ h : i < (registry a).size,
      ref a = .ok ((initial a).putBuilder (by decide) i h
        { a.builder i with withdrawableEpoch := epoch.toUInt64 })

def Stored (a : Args) (m b : Memory) (o : Outcome) :=
  HoldsU64 b a.out (if o = .overflow then 4 else 0) ∧
  match o with
  | .update i v => i < a.size ∧ HoldsU64 b (record a i+88) v ∧
      ∀ q, Within a.state a.extent q → ¬Within (record a i+88) 8 q → b q = m q
  | _ => ∀ q, Within a.state a.extent q → b q = m q

def Result (m : Memory) (a : Args) (st : Nat) (b : Memory) :=
  st = 0 ∧ ∃ o, Agreement a o ∧ Stored a m b o

def spec : Spec Args where
  name := "lantern_process_builder_exit_request"
  entry := Entry
  readable := fun _ a => Readable a
  writable := fun _ a => Writable a
  state := fun _ a => Within a.state a.extent
  result := Result
  sufficient := fun _ _ => True
  secret := fun _ _ _ => False
  callees := []
  stackBound
    | .x86_64, _, _ => 8
    | _, _, _ => 0

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a st b _ _ res
  change Result m a st b at res
  rw [res.1]
  decide

end Lantern.Reference.ProcessBuilderExitRequest
