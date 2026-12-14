import EthLib.Consensus.BeaconApi.StateQueries
import LanternReference.NodePending

/-! Pending operation words select pinned Beacon API state queries, then local Node views. -/
namespace Lantern.Reference.ApiPendingKind

open Lantern.Models Lantern.Contract
open EthLib.Consensus EthLib.Consensus.BeaconApi

abbrev Kind := NodePending.Kind

structure Args where
  preset : Lantern.Models.Preset
  op : Nat
  out : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) : List Nat := [a.op, a.out]

def operation : Kind → Nat
  | .deposits => 15
  | .partialWithdrawals => 16
  | .consolidations => 14
  | .builderPayments => 78
  | .builderWithdrawals => 79

def query : Kind → StateQuery
  | .deposits => .pendingDeposits
  | .partialWithdrawals => .pendingPartialWithdrawals
  | .consolidations => .pendingConsolidations
  | .builderPayments => .builderPendingPayments
  | .builderWithdrawals => .builderPendingWithdrawals

def decode : Nat → Option StateQuery
  | 14 => some .pendingConsolidations
  | 15 => some .pendingDeposits
  | 16 => some .pendingPartialWithdrawals
  | 78 => some .builderPendingPayments
  | 79 => some .builderPendingWithdrawals
  | _ => none

def kind : StateQuery → Option Kind
  | .pendingDeposits => some .deposits
  | .pendingPartialWithdrawals => some .partialWithdrawals
  | .pendingConsolidations => some .consolidations
  | .builderPendingPayments => some .builderPayments
  | .builderPendingWithdrawals => some .builderWithdrawals
  | _ => none

def select (op : Nat) : Option Kind := (decode op).bind kind

theorem decode_operation (k : Kind) : decode (operation k) = some (query k) := by
  cases k <;> rfl

theorem select_operation (k : Kind) : select (operation k) = some k := by
  cases k <;> rfl

/-- The exact unsigned predicates that admit a call in the two stream paths. -/
def dispatch (op : Address) : Bool := (op - 14#64).ule 2#64 || (op - 78#64).ule 1#64

theorem dispatch_iff (op : Address) : dispatch op = true ↔ ∃ k, op.toNat = operation k := by
  constructor
  · intro h
    have h' : op = 14#64 ∨ op = 15#64 ∨ op = 16#64 ∨ op = 78#64 ∨ op = 79#64 := by
      unfold dispatch at h
      simp only [Bool.or_eq_true, BitVec.ule_eq_decide, decide_eq_true_eq] at h
      bv_omega
    rcases h' with h' | h' | h' | h' | h' <;> subst op
    · exact ⟨.consolidations, rfl⟩
    · exact ⟨.deposits, rfl⟩
    · exact ⟨.partialWithdrawals, rfl⟩
    · exact ⟨.builderPayments, rfl⟩
    · exact ⟨.builderWithdrawals, rfl⟩
  · rintro ⟨k, h⟩
    have heq : op = addr (operation k) := by
      apply BitVec.eq_of_toNat_eq
      rw [h]
      cases k <;> rfl
    rw [heq]
    cases k <;> decide

/-- The actual typed ETHLIB projections, with only their collection wrappers removed. -/
def projection (a : NodePending.Args) (k : Kind)
    (s : BeaconState (NodePending.toEthLibPreset a.preset) (forkToEthLib a.fork)) :
    Option (Array k.item) :=
  match k with
  | .deposits => (pendingDeposits s).toOption.map (·.data)
  | .partialWithdrawals => (pendingPartialWithdrawals s).toOption.map (·.data)
  | .consolidations => (pendingConsolidations s).toOption.map (·.data)
  | .builderPayments => (builderPendingPayments s).toOption.map (·.elements.toArray)
  | .builderWithdrawals => (builderPendingWithdrawals s).toOption.map (·.data)

theorem projection_eq (a : NodePending.Args) (k : Kind)
    (s : BeaconState (NodePending.toEthLibPreset a.preset) (forkToEthLib a.fork)) :
    projection a k s = NodePending.fieldItems a k s := by
  cases k <;> simp only [projection, pendingDeposits, pendingPartialWithdrawals,
    pendingConsolidations, builderPendingPayments, builderPendingWithdrawals, sinceFork,
    NodePending.fieldItems, NodePending.Kind.item] <;> split <;> rfl

theorem projects_json (a : NodePending.Args) (k : Kind)
    (s : BeaconState (NodePending.toEthLibPreset a.preset) (forkToEthLib a.fork)) :
    stateQuery s (query k) =
      match k with
      | .deposits => versioned (forkToEthLib a.fork) (pendingDeposits s)
      | .partialWithdrawals => versioned (forkToEthLib a.fork) (pendingPartialWithdrawals s)
      | .consolidations => versioned (forkToEthLib a.fork) (pendingConsolidations s)
      | .builderPayments => versioned (forkToEthLib a.fork) (builderPendingPayments s)
      | .builderWithdrawals => versioned (forkToEthLib a.fork) (builderPendingWithdrawals s) := by
  cases k <;> rfl

theorem projects_ssz (a : NodePending.Args) (k : Kind)
    (s : BeaconState (NodePending.toEthLibPreset a.preset) (forkToEthLib a.fork)) :
    stateQuerySsz s (query k) =
      match k with
      | .deposits => some (pendingDeposits s >>= apiSszOr500)
      | .partialWithdrawals => some (pendingPartialWithdrawals s >>= apiSszOr500)
      | .consolidations => some (pendingConsolidations s >>= apiSszOr500)
      | .builderPayments => some (builderPendingPayments s >>= apiSszOr500)
      | .builderWithdrawals => some (builderPendingWithdrawals s >>= apiSszOr500) := by
  cases k <;> rfl

structure Entry (m : Memory) (a : Args) : Prop where
  opAligned : a.op % 8 = 0
  opFits : Fits a.op 8
  outAligned : a.out % 8 = 0
  outFits : Fits a.out 8
  apart : Apart a.op 8 a.out 8
  valid : ∃ k, u64At m a.op = operation k

def readable (_ : Memory) (a : Args) (p : Address) : Prop := Within a.op 8 p
def writable (_ : Memory) (a : Args) (p : Address) : Prop := Within a.out 8 p

def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧
  ∃ k, select (u64At m a.op) = some k ∧ HoldsU64 m' a.out k.number

def spec : Spec Args where
  name := "lantern_api_pending_kind"
  entry := Entry
  readable := readable
  writable := writable
  state := fun _ _ _ => False
  resourceFootprint := fun _ _ _ => False
  result := result
  sufficient := fun _ _ => True
  secret := fun _ _ _ => False
  callees := []
  effects := fun _ _ _ es => es = []
  stackBound
    | .x86_64, _, _ => 8
    | _, _, _ => 0

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a status m' _ _ h
  have hs : status = Status.OK := h.1
  rw [hs]
  decide

theorem inWord {a j : Nat} (hf : Fits a 8) (hj : j < 8) :
    Within a 8 (addr a + addr j) := by
  rw [← BitVec.ofNat_add]
  unfold Within
  unfold Fits at hf
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

theorem op_agrees {m₁ m₂ : Memory} {a : Args} (h : Entry m₁ a)
    (hpub : ∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) :
    u64At m₁ a.op = u64At m₂ a.op := by
  apply SaturatingSub.u64At_of_sameBytes
  intro j hj
  have hp := inWord h.opFits hj
  simpa only [← BitVec.ofNat_add] using hpub _ hp not_false

def ControlTrace (M : Machine Args) (execution : M.Env → M.Final → List Address → Prop) : Prop :=
  ∀ e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂,
    spec.entry m₁ a → spec.entry m₂ a →
    M.admissible e₁ m₁ a → M.admissible e₂ m₂ a → M.samePublic e₁ e₂ →
    (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    execution e₁ f₁ pcs₁ → execution e₂ f₂ pcs₂ → pcs₁ = pcs₂

end Lantern.Reference.ApiPendingKind
