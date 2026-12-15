import LanternReference.RlpHeader
import LanternReference.SeenSize
import EthLib.Consensus.Containers.Requests

namespace Lantern.Reference.ParentRoom

open Lantern.Contract Lantern.Models
structure Args where
  preset : Preset
  view : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.view]

structure Growth where
  deposits : Nat
  withdrawals : Nat
  consolidations : Nat
  builders : Nat

/-- The storage bound reserves a deposit even for a switch to compounding.
A builder withdrawal can also be appended independently of these request counts. -/
def reservations (g : Growth) :=
  [g.deposits + g.consolidations, g.withdrawals, g.consolidations, g.builders, 1]

def fromRequests {p : EthLib.Consensus.Preset}
    (q : EthLib.Consensus.ExecutionRequests p .glamsterdam) : Growth :=
  ⟨q.deposits.data.size, q.withdrawals.data.size, q.consolidations.data.size,
    (q.builderDeposits (by decide)).data.size⟩

def field (m : Memory) (a : Args) (d : Nat) := SeenSize.ethRead m (a.view+d) 8
def counts (m : Memory) (a : Args) : Growth :=
  ⟨field m a 88, field m a 96, field m a 104, field m a 112⟩

def fitsList (m : Memory) (a : Args) (d stride n : Nat) :=
  (field m a (d+8) + n) * stride ≤ field m a (d+16) - field m a d

def accommodates (m : Memory) (a : Args) (g : Growth) :=
  fitsList m a 0 192 (g.deposits + g.consolidations) ∧
  fitsList m a 16 24 g.withdrawals ∧ fitsList m a 32 16 g.consolidations ∧
  fitsList m a 48 96 g.builders ∧ fitsList m a 64 40 1

def enough (m : Memory) (a : Args) := accommodates m a (counts m a)
instance (m : Memory) (a : Args) : Decidable (enough m a) := by
  unfold enough accommodates fitsList
  infer_instance

def ref (m : Memory) (a : Args) := if enough m a then Status.OK else Status.BUFFER_TOO_SMALL

theorem typed {p : EthLib.Consensus.Preset} (q : EthLib.Consensus.ExecutionRequests p .glamsterdam)
    (m : Memory) (a : Args) (hq : counts m a = fromRequests q) :
    ref m a = Status.OK ↔ accommodates m a (fromRequests q) := by
  rw [ref, ← hq]
  change (if enough m a then Status.OK else Status.BUFFER_TOO_SMALL) = Status.OK ↔ enough m a
  split <;> simp_all [Status.OK,Status.BUFFER_TOO_SMALL]

def sane (m : Memory) (a : Args) (d stride : Nat) :=
  field m a d ≤ field m a (d+16) ∧ fitsList m a d stride 0

structure Entry (m : Memory) (a : Args) : Prop where
  viewAligned : a.view % 8 = 0
  viewFits : Fits a.view 120
  deposits : sane m a 0 192
  withdrawals : sane m a 16 24
  consolidations : sane m a 32 16
  builders : sane m a 48 96
  pending : sane m a 64 40
  sizes : ∀ n ∈ reservations (counts m a), n < 2^58

def readable (_ : Memory) (a : Args) (p : Address) := Within a.view 120 p
def writable (_ : Memory) (_ : Args) (_ : Address) : Prop := False

def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = ref m a ∧ m' = m

def stackBytes : Isa → Nat
  | .x86_64 => 8
  | .arm64 | .riscv64 => 0

def spec : Spec Args where
  name := "lantern_parent_room"
  entry := Entry
  readable := readable
  writable := writable
  state _ _ _ := False
  resourceFootprint _ _ _ := False
  result := result
  sufficient := enough
  secret _ _ _ := False
  callees := []
  effects _ _ _ effs := effs = []
  stackBound isa _ _ := stackBytes isa

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a status m' _ h hr
  have eq : status = ref m a := hr.1
  rw [eq,ref,ite_eq_left (show enough m a from h)]
  decide

theorem readHeader {m : Memory} {a : Args} {d j : Nat} (he : Entry m a) (hd : d+8 ≤ 120) (hj : j < 8) :
    readable m a (addr (a.view+d) + addr j) := RlpHeader.inside he.viewFits hd hj

abbrev ControlTrace (machine : Machine Args)
    (executed : machine.Env → machine.Final → List Address → Prop) : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Address), Entry m₁ a → Entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, readable m₁ a p → m₁ p = m₂ p) →
    executed e₁ f₁ pcs₁ → executed e₂ f₂ pcs₂ → pcs₁ = pcs₂

end Lantern.Reference.ParentRoom
