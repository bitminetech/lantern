import LanternReference.AppendPendingDeposit
import LanternReference.EpochReset
import EthLib.Consensus.Transition.Block

namespace Lantern.Reference.ProcessEth1Data

open Lantern.Models Lantern.Contract
open EthLib.Consensus (BeaconState BeaconBlockBody Eth1Data processEth1Data)
export EpochReset (Write)
export GetCurrentEpoch (u64At_lt)
export AppendPendingDeposit (eqBytes readCongr)
export NodeBuilders (toEthLibPreset fixedBytes)

abbrev Words := Vector Nat 9

/-- The two word arrays describe input bytes only. Entry binds every element to memory. -/
structure Args where
  preset : Preset
  fork : Fork
  state : Nat
  body : Nat
  config : Nat
  scratch : Nat
  out : Nat
  extent : Nat
  bodyBytes : Nat
  work : Nat
  start : Nat
  count : Nat
  next : Nat
  vote : Words
  rows : Array Words
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.state,a.body,a.config,a.scratch,a.out]
def field : Preset → Nat | .mainnet => 0x80110 | .minimal => 0x1110
def bits : Preset → Nat | .mainnet => 11 | .minimal => 5
def period : Preset → Nat | .mainnet => 2048 | .minimal => 32
def bound (a : Args) := period a.preset
def base (a : Args) := a.state + field a.preset
def counter (a : Args) := base a + 8
def selected (a : Args) := a.state + (field a.preset - 72)
def src (a : Args) := a.body + 104
def row (a : Args) (i : Nat) := a.state + a.start + 72*i
def dst (a : Args) := row a a.count
def room (a : Args) := a.next - a.start - a.count * 72
def word (v : Words) (j : Nat) := v[j]?.getD 0
def previous (a : Args) (i : Nat) := a.rows[i]?.getD (Vector.replicate 9 0)
def same (a : Args) (i : Nat) := previous a i = a.vote
instance (a : Args) (i : Nat) : Decidable (same a i) := by unfold same;infer_instance
def tally (a : Args) : Nat → Nat
  | 0 => 1
  | i+1 => if same a i then tally a i + 1 else tally a i
def wins (a : Args) := bound a / 2 < tally a a.count
instance (a : Args) : Decidable (wins a) := by unfold wins;infer_instance

def sufficient (a : Args) := 1048576 ≤ a.work ∧ a.count < bound a ∧ 72 ≤ room a
instance (a : Args) : Decidable (sufficient a) := by unfold sufficient;infer_instance

def wordsAt (m : Memory) (p : Nat) : Words := Vector.ofFn fun i => u64At m (p+8*i.val)
def voteAt (m : Memory) (p : Nat) : Eth1Data :=
  ⟨Vector.ofFn fun i => byteAt m (p+i.val),UInt64.ofNat (u64At m (p+32)),
   Vector.ofFn fun i => byteAt m (p+40+i.val)⟩

structure Entry (m : Memory) (a : Args) : Prop where
  stateFit : Fits a.state a.extent
  bodyFit : Fits a.body a.bodyBytes
  configFit : Fits a.config 1928
  workFit : Fits a.scratch a.work
  outFit : Fits a.out 8
  stateAligned : a.state % 8 = 0
  bodyAligned : a.body % 8 = 0
  configAligned : a.config % 8 = 0
  workAligned : a.scratch % 8 = 0
  outAligned : a.out % 8 = 0
  stateBody : Apart a.state a.extent a.body a.bodyBytes
  stateConfig : Apart a.state a.extent a.config 1928
  stateWork : Apart a.state a.extent a.scratch a.work
  stateOut : Apart a.state a.extent a.out 8
  workBody : Apart a.scratch a.work a.body a.bodyBytes
  workConfig : Apart a.scratch a.work a.config 1928
  workOut : Apart a.scratch a.work a.out 8
  outBody : Apart a.out 8 a.body a.bodyBytes
  outConfig : Apart a.out 8 a.config 1928
  header : 8 ≤ a.work
  hasVote : 176 ≤ a.bodyBytes
  fixed : fixedBytes a.preset a.fork ≤ a.start
  aligned : a.start % 8 = 0
  nextAligned : a.next % 8 = 0
  live : a.start + a.count*72 ≤ a.next
  fits : a.next ≤ a.extent
  valid : a.count ≤ bound a
  stateEq : u64At m a.state = a.extent
  bodyEq : u64At m a.body = a.bodyBytes
  workEq : u64At m a.scratch = a.work
  startEq : u64At m (base a) = a.start
  countEq : u64At m (base a+8) = a.count
  nextEq : u64At m (base a+24) = a.next
  voteEq : wordsAt m (src a) = a.vote
  rowsEq : (Array.range a.count).map (fun i => wordsAt m (row a i)) = a.rows

def Readable (a : Args) (q : Address) :=
  Within a.state a.extent q ∨ Within a.body a.bodyBytes q ∨ Within a.scratch 8 q
def Writable (a : Args) (q : Address) :=
  sufficient a ∧ (Within a.out 8 q ∨ Within (counter a) 8 q ∨ Within (dst a) 72 q ∨
    (wins a ∧ Within (selected a) 72 q))

def votes (m : Memory) (a : Args) (n : Nat) :=
  (Array.range n).map fun i => voteAt m (row a i)
abbrev StateAt (a : Args) := BeaconState (toEthLibPreset a.preset) (forkToEthLib a.fork)
abbrev BodyAt (a : Args) := BeaconBlockBody (toEthLibPreset a.preset) (forkToEthLib a.fork)
theorem before (a : Args) : forkToEthLib a.fork < .hegota := by cases a.fork <;> decide

def Matches (m f : Memory) (a : Args) : Prop :=
  ∀ (s : StateAt a) (b : BodyAt a),
    (s.eth1DataVotes (before a)).data = votes m a a.count →
    s.eth1Data (before a) = voteAt m (selected a) →
    b.eth1Data (before a) = voteAt m (src a) →
    ∃ t, processEth1Data (before a) s b = .ok t ∧
      (t.eth1DataVotes (before a)).data = votes f a (a.count+1) ∧
      HoldsU64 f (counter a) (t.eth1DataVotes (before a)).data.size ∧
      t.eth1Data (before a) = voteAt f (selected a)

def result (m : Memory) (a : Args) (status : Nat) (f : Memory) : Prop :=
  if sufficient a then status = 0 ∧ HoldsU64 f a.out 0 ∧ Matches m f a else status = 1 ∧ f = m

def Post (m : Memory) (a : Args) (status : Nat) (f : Memory) :=
  result m a status f ∧ ∀ q, ¬Writable a q → f q = m q

def spec : Spec Args where
  name := "lantern_process_eth1_data"
  entry := Entry
  readable := fun _ a => Readable a
  writable := fun _ a => Writable a
  state := fun _ a => Within a.state a.extent
  resourceFootprint := fun _ _ _ => False
  result := result
  sufficient := fun _ => sufficient
  secret := fun _ _ _ => False
  callees := []
  effects := fun _ _ _ es => es = []
  stackBound
    | .x86_64, _, _ => 8
    | _, _, _ => 0

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a status f _ hs h
  change result m a status f at h
  change sufficient a at hs
  rw [result,ite_eq_left hs] at h
  rw [h.1]
  decide

abbrev ControlTrace (machine : Machine Args)
    (executed : machine.Env → machine.Final → List Address → Prop) : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Address), Entry m₁ a → Entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    executed e₁ f₁ pcs₁ → executed e₂ f₂ pcs₂ → pcs₁ = pcs₂

end Lantern.Reference.ProcessEth1Data
