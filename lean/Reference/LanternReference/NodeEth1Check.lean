import EthLib.Consensus.HonestProposer
import LanternReference.NodeBuilders

/-! The portable deposit follower check for a fork-selected BeaconState. -/
namespace Lantern.Reference.NodeEth1Check

open Lantern.Models Lantern.Contract EthLib.Consensus

structure Args where
  fork : Fork
  preset : Lantern.Models.Preset
  state : Nat
  stateBytes : Nat
  out : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) : List Nat := [a.state, a.out]

abbrev fixedBytes := NodeBuilders.fixedBytes
abbrev toEthLibPreset := NodeBuilders.toEthLibPreset

def indexOffset : Lantern.Models.Preset → Nat
  | .mainnet => 0x80120
  | .minimal => 0x1120

def requestsOffset : Lantern.Models.Preset → Nat
  | .mainnet => 0x29c288
  | .minimal => 0x2888

/-- Archive layout of the formerly consulted field. Gloas inserts two words
before it. The leaf only uses the Electra displacement. -/
def requestsLayoutOffset (p : Lantern.Models.Preset) (f : Fork) : Nat :=
  requestsOffset p + (if f == .gloas then 16 else 0)

def compares (f : Fork) : Bool :=
  decide (EthLib.Base.Fork.pectra ≤ forkToEthLib f ∧ forkToEthLib f < EthLib.Base.Fork.fusaka)

def deprecated (f : Fork) : Bool :=
  decide (EthLib.Base.Fork.fusaka ≤ forkToEthLib f)

theorem compares_eq (f : Fork) : compares f = (f == .electra) := by cases f <;> decide

theorem requestsLayoutBound (p : Lantern.Models.Preset) (f : Fork)
    (present : compares f = true ∨ deprecated f = true) :
    requestsLayoutOffset p f + 8 ≤ fixedBytes p f := by
  cases p <;> cases f <;> first | decide | exact False.elim (by
    rcases present with h | h <;> exact Bool.noConfusion h)

theorem indexBound (p : Lantern.Models.Preset) (f : Fork) :
    indexOffset p + 8 ≤ fixedBytes p f := by cases p <;> cases f <;> decide

theorem requestsBound (p : Lantern.Models.Preset) (f : Fork) (h : compares f = true) :
    requestsOffset p + 8 ≤ fixedBytes p f := by
  have hf : f = .electra := by simpa only [compares_eq, beq_iff_eq] using h
  subst f
  cases p <;> decide

theorem indexAligned (p : Lantern.Models.Preset) : indexOffset p % 8 = 0 := by cases p <;> decide

theorem requestsAligned (p : Lantern.Models.Preset) : requestsOffset p % 8 = 0 := by cases p <;> decide

theorem beforeHeze (f : Fork) : forkToEthLib f < .hegota := by cases f <;> decide

def index (m : Memory) (a : Args) : Nat := u64At m (a.state + indexOffset a.preset)

def requestsStart (m : Memory) (a : Args) : Nat := u64At m (a.state + requestsOffset a.preset)

def bridgeFlag (f : Fork) (deposit requests : Nat) : Nat :=
  if deprecated f then 0 else if compares f then (if deposit = requests then 0 else 1) else 1

theorem bridgeFlag_bound (f : Fork) (deposit requests : Nat) :
    bridgeFlag f deposit requests ≤ 1 := by
  unfold bridgeFlag
  split <;> (try split) <;> (try split) <;> decide

def bridge (m : Memory) (a : Args) : Nat := bridgeFlag a.fork (index m a) (requestsStart m a)

abbrev outBytes : Nat := 16

structure Entry (m : Memory) (a : Args) : Prop where
  stateAligned : a.state % 8 = 0
  outAligned : a.out % 8 = 0
  stateFits : Fits a.state a.stateBytes
  outFits : Fits a.out outBytes
  apart : Apart a.out outBytes a.state a.stateBytes
  stateSized : HoldsU64 m a.state a.stateBytes
  fixedFits : fixedBytes a.preset a.fork ≤ a.stateBytes

def readable (_ : Memory) (a : Args) (p : Address) : Prop := Within a.state a.stateBytes p

def writable (_ : Memory) (a : Args) (p : Address) : Prop := Within a.out outBytes p

def result (m : Memory) (a : Args) (status : Nat) (after : Memory) : Prop :=
  SameBytes m after a.state a.stateBytes ∧ status = Status.OK ∧
  HoldsU64 after a.out (bridge m a) ∧ HoldsU64 after (a.out + 8) (index m a)

def spec : Spec Args where
  name := "lantern_node_eth1_check"
  entry := Entry
  readable := readable
  writable := writable
  state := readable
  result := result
  sufficient _ _ := True
  secret _ a p := ¬Within (a.state + indexOffset a.preset) 8 p
  callees := []
  stackBound _ _ _ := 96

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a status after _ _ h
  have hs := (show result m a status after from h).2.1
  rw [hs]
  decide

/-- The two portable words represent the pinned typed fields. The second is
only an input to this check at Electra. Other BeaconState values are immaterial. -/
def Represents (m : Memory) (a : Args)
    (s : BeaconState (toEthLibPreset a.preset) (forkToEthLib a.fork)) : Prop :=
  index m a = (s.eth1DepositIndex (beforeHeze a.fork)).toNat ∧
  ∀ hf : .pectra ≤ forkToEthLib a.fork ∧ forkToEthLib a.fork < .fusaka,
    requestsStart m a = (s.depositRequestsStartIndex ⟨hf.1, beforeHeze a.fork⟩).toNat

def ethLibFlag (p : Lantern.Models.Preset) (f : Fork)
    (s : BeaconState (toEthLibPreset p) (forkToEthLib f)) : Nat :=
  if hf : .pectra ≤ forkToEthLib f ∧ forkToEthLib f < .fusaka then
    if s.eth1DepositIndex (beforeHeze f) = s.depositRequestsStartIndex ⟨hf.1, beforeHeze f⟩
      then 0 else 1
  else if deprecated f then 0 else 1

theorem ethLibAgreement {m : Memory} {a : Args}
    (s : BeaconState (toEthLibPreset a.preset) (forkToEthLib a.fork))
    (represented : Represents m a s) : bridge m a = ethLibFlag a.preset a.fork s := by
  by_cases h : .pectra ≤ forkToEthLib a.fork ∧ forkToEthLib a.fork < .fusaka
  · have n : deprecated a.fork = false := by
      change decide (.fusaka ≤ forkToEthLib a.fork) = false
      exact decide_eq_false (Nat.not_le_of_lt h.2)
    have c : compares a.fork = true := decide_eq_true h
    simp only [bridge, bridgeFlag, ethLibFlag, n, c, Bool.false_eq_true, ite_false,
      ite_true, dite_eq_left h, represented.1, represented.2 h, UInt64.toNat_inj]
  · have c : compares a.fork = false := decide_eq_false h
    simp only [bridge, bridgeFlag, ethLibFlag, c, Bool.false_eq_true, ite_false, dite_eq_right h]

theorem ethLibResult {m after : Memory} {a : Args} {status : Nat}
    (s : BeaconState (toEthLibPreset a.preset) (forkToEthLib a.fork))
    (represented : Represents m a s) (h : result m a status after) :
    HoldsU64 after a.out (ethLibFlag a.preset a.fork s) ∧
      HoldsU64 after (a.out + 8) (s.eth1DepositIndex (beforeHeze a.fork)).toNat := by
  rw [← ethLibAgreement s represented, ← represented.1]
  exact h.2.2

/-- A closed Electra bridge is the early-result branch of the pinned proposer vote. -/
theorem electraVoteWhenClosed {Block : Type} (p : Lantern.Models.Preset) (config : Config)
    (s : BeaconState (toEthLibPreset p) .pectra) (timestamp : Block → UInt64)
    (blockData : Block → Eth1Data) (chain : List Block)
    (h : ethLibFlag p .electra s = 0) :
    getEth1Vote config s (by decide) timestamp blockData chain = .ok (s.eth1Data (by decide)) := by
  have he : (EthLib.Base.Fork.pectra ≤ EthLib.Base.Fork.pectra) := by decide
  have he' : EthLib.Base.Fork.pectra ≤ EthLib.Base.Fork.pectra ∧
      EthLib.Base.Fork.pectra < EthLib.Base.Fork.fusaka := by decide
  have equal : s.eth1DepositIndex (by decide) = s.depositRequestsStartIndex ⟨he, by decide⟩ := by
    change (if _ : .pectra ≤ EthLib.Base.Fork.pectra ∧ EthLib.Base.Fork.pectra < .fusaka
          then if s.eth1DepositIndex (by decide) = s.depositRequestsStartIndex ⟨he, by decide⟩
            then 0 else 1 else if deprecated .electra then 0 else 1) = 0 at h
    rw [dite_eq_left he'] at h
    split at h <;> first | assumption | contradiction
  simp [getEth1Vote, he, equal]
  rfl

def ControlTrace (M : Machine Args) (execution : M.Env → M.Final → List Address → Prop) : Prop :=
  ∀ e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂, spec.entry m₁ a → spec.entry m₂ a →
    M.admissible e₁ m₁ a → M.admissible e₂ m₂ a → M.samePublic e₁ e₂ →
    (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    execution e₁ f₁ pcs₁ → execution e₂ f₂ pcs₂ → pcs₁ = pcs₂

end Lantern.Reference.NodeEth1Check
