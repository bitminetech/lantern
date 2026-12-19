import LanternReference.GetEligibleValidatorIndices
import EthLib.Consensus.Transition.Requests

namespace Lantern.Reference.ProcessPendingConsolidations

open Lantern.Models Lantern.Contract
open EthLib.Consensus (Validator BeaconState PendingConsolidation processPendingConsolidations)
open GetEligibleValidatorIndices (toEthLibPreset log2SlotsPerEpoch item)

inductive Mode where
  | mainnet | mainnetG | minimal | minimalG
  deriving DecidableEq, Repr

def Mode.preset : Mode → Preset
  | .mainnet | .mainnetG => .mainnet
  | .minimal | .minimalG => .minimal

structure Args where
  preset : Preset
  fork : Fork
  electra : .pectra ≤ forkToEthLib fork
  state : Nat
  config : Nat
  scratch : Nat
  out : Nat
  extent : Nat
  capacity : Nat
  offset : Nat
  start : Nat
  pending : Nat
  slot : UInt64
  items : Array Validator
  balances : Array UInt64
  queue : Array PendingConsolidation

def Args.mode (a : Args) : Mode :=
  match a.preset,a.fork with
  | .mainnet,.gloas => .mainnetG
  | .mainnet,_ => .mainnet
  | .minimal,.gloas => .minimalG
  | .minimal,_ => .minimal

def argsList (a : Args) := [a.state,a.config,a.scratch,a.out]

def registry (a : Args) : GetEligibleValidatorIndices.Args :=
  ⟨a.preset,a.fork,a.state,a.scratch,a.extent,a.capacity,a.offset,a.slot,a.items⟩

def Args.validators (a : Args) := a.items.size
def Args.count (a : Args) := a.queue.size
def validatorsOffset (p : Mode) := GetEligibleValidatorIndices.valRef p.preset
def queueOffset : Mode → Nat
  | .mainnet => 0x29c2d8
  | .mainnetG => 0x29c2e8
  | .minimal => 0x28d8
  | .minimalG => 0x28e8
def field (a : Args) := a.state + validatorsOffset a.mode
def queueField (a : Args) := a.state + queueOffset a.mode
def record (a : Args) (j : Nat) := a.state + a.offset + 128*j
def cell (a : Args) (j : Nat) := a.state + a.start + 8*j
def ticket (a : Args) (i : Nat) := a.state + a.pending + 16*i
def current (a : Args) := GetEligibleValidatorIndices.current (registry a)
def following (a : Args) := current a + 1
def request (a : Args) (i : Nat) := a.queue[i]?.getD ⟨0,0⟩
def src (a : Args) (i : Nat) := (request a i).sourceIndex.toNat
def dst (a : Args) (i : Nat) := (request a i).targetIndex.toNat
def slashed (a : Args) (i : Nat) := (item (registry a) (src a i)).slashed
def withdraw (a : Args) (i : Nat) := (item (registry a) (src a i)).withdrawableEpoch.toNat
def effective (a : Args) (i : Nat) := (item (registry a) (src a i)).effectiveBalance.toNat
def bal (xs : Array UInt64) (j : Nat) := (xs[j]?.getD 0).toNat
def moved (a : Args) (i : Nat) (xs : Array UInt64) := min (bal xs (src a i)) (effective a i)
def credit (a : Args) (i : Nat) (xs : Array UInt64) := bal xs (dst a i) + moved a i xs
def debit (a : Args) (i : Nat) (xs : Array UInt64) := bal xs (src a i) - moved a i xs
def transferred (a : Args) (i : Nat) (xs : Array UInt64) :=
  (xs.setIfInBounds (src a i) (UInt64.ofNat (debit a i xs))).setIfInBounds
    (dst a i) (UInt64.ofNat (credit a i xs))

def Readable (a : Args) (q : Address) := Within a.state a.extent q
def Writable (a : Args) (q : Address) :=
  Within a.out 8 q ∨ Within (cell a 0) (8*a.validators) q ∨
  Within (queueField a+8) 8 q ∨ Within (ticket a 0) (16*a.count) q

structure Entry (m : Memory) (a : Args) : Prop where
  validators : GetEligibleValidatorIndices.Entry m (registry a)
  configFit : Fits a.config 1928
  configAligned : a.config%8 = 0
  outFit : Fits a.out 8
  outAligned : a.out%8 = 0
  workConfig : Apart a.scratch a.capacity a.config 1928
  workOut : Apart a.scratch a.capacity a.out 8
  stateOut : Apart a.state a.extent a.out 8
  stateConfig : Apart a.state a.extent a.config 1928
  outConfig : Apart a.out 8 a.config 1928
  balanceOffset : u64At m (field a+16) = a.start
  balanceCount : u64At m (field a+24) = a.validators
  pendingOffset : u64At m (queueField a) = a.pending
  pendingCount : u64At m (queueField a+8) = a.count
  balancesAligned : a.start%8 = 0
  queueAligned : a.pending%8 = 0
  afterRows : a.offset+128*a.validators ≤ a.start
  afterBalances : a.start+8*a.validators ≤ a.pending
  fits : a.pending+16*a.count ≤ a.extent
  size : a.balances.size = a.validators
  balances : ∀ j, j < a.validators → u64At m (cell a j) = bal a.balances j
  queue : ∀ i, i < a.count → u64At m (ticket a i) = src a i ∧
    u64At m (ticket a i+8) = dst a i
  indices : ∀ i, i < a.count → src a i < a.validators ∧ dst a i < a.validators

abbrev Pre (a : Args) := BeaconState (toEthLibPreset a.preset) (forkToEthLib a.fork)
abbrev Balances (a : Args) := EthLib.Consensus.Balances (toEthLibPreset a.preset) (forkToEthLib a.fork)
abbrev Queue (a : Args) := EthLib.Consensus.PendingConsolidations (toEthLibPreset a.preset) (forkToEthLib a.fork)

structure Matches (a : Args) (s : Pre a) : Prop where
  slot : s.slot = a.slot
  items : s.validators.data = a.items
  balances : s.balances.data = a.balances
  queue : (s.pendingConsolidations a.electra).data = a.queue

inductive Pass (a : Args) : Nat → Array UInt64 → Nat → Array UInt64 → Nat → Prop
  | done {xs} : Pass a a.count xs a.count xs 0
  | stop {i xs} (hi : i < a.count) (no : slashed a i = false) (waitFor : following a < withdraw a i) :
      Pass a i xs i xs 0
  | skip {i xs k ys err} (hi : i < a.count) (sl : slashed a i = true)
      (tail : Pass a (i+1) xs k ys err) : Pass a i xs k ys err
  | same {i xs k ys err} (hi : i < a.count) (no : slashed a i = false)
      (due : withdraw a i ≤ following a) (eq : src a i = dst a i)
      (tail : Pass a (i+1) xs k ys err) : Pass a i xs k ys err
  | move {i xs k ys err} (hi : i < a.count) (no : slashed a i = false)
      (due : withdraw a i ≤ following a) (ne : src a i ≠ dst a i)
      (ok : credit a i xs < 2^64) (tail : Pass a (i+1) (transferred a i xs) k ys err) :
      Pass a i xs k ys err
  | overflow {i xs} (hi : i < a.count) (no : slashed a i = false)
      (due : withdraw a i ≤ following a) (ne : src a i ≠ dst a i)
      (bad : 2^64 ≤ credit a i xs) : Pass a i xs i xs 4

def Stored (a : Args) (xs : Array UInt64) (b : Memory) :=
  xs.size = a.validators ∧ ∀ j, j < a.validators → u64At b (cell a j) = bal xs j

def Remaining (a : Args) (k : Nat) (b : Memory) :=
  HoldsU64 b (queueField a+8) (a.count-k) ∧ ∀ i, i < a.count-k →
    u64At b (ticket a i) = src a (k+i) ∧ u64At b (ticket a i+8) = dst a (k+i)

def Agreement (a : Args) (k : Nat) (xs : Array UInt64) (err : Nat) :=
  ∀ s, Matches a s →
    if err = 0 then ∃ bs : Balances a, ∃ q : Queue a,
      bs.data = xs ∧ q.data = a.queue.extract k ∧
      processPendingConsolidations s a.electra =
        .ok { s with balances := bs, pendingConsolidations := fun _ => q }
    else ∃ e, processPendingConsolidations s a.electra = .error (.accessor (.arith e))

def Result (a : Args) (st : Nat) (b : Memory) :=
  st = 0 ∧ ∃ k xs err, Pass a 0 a.balances k xs err ∧ HoldsU64 b a.out err ∧
    Stored a xs b ∧ Remaining a (if err = 0 then k else 0) b ∧ Agreement a k xs err

def spec : Spec Args where
  name := "lantern_process_pending_consolidations"
  entry := Entry
  readable := fun _ a => Readable a
  writable := fun _ a => Writable a
  state := fun _ a => Within a.state a.extent
  resourceFootprint := fun _ _ _ => False
  result := fun _ a => Result a
  sufficient := fun _ _ => True
  secret := fun _ _ _ => False
  callees := []
  effects := fun _ _ _ es => es = []
  stackBound
    | .x86_64, _, _ => 8
    | _, _, _ => 0

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a st b _ _ h
  change Result a st b at h
  rw [h.1]
  decide

end Lantern.Reference.ProcessPendingConsolidations
