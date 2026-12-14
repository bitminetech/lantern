import EthLib.Consensus.Gossip.Message
import LanternReference.NodeForkLimit
import LanternReference.AppFork
import LanternReference.SeenSize

namespace Lantern.Reference.NodeOpFork

open Lantern.Models Lantern.Contract

structure Args where
  preset : Preset
  view : Nat
  out : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.view, a.out]

structure Entry (m : Memory) (a : Args) : Prop where
  viewAligned : a.view % 8 = 0
  viewFit : Fits a.view 16
  outAligned : a.out % 8 = 0
  outFits : Fits a.out 8
  disjoint : Apart a.out 8 a.view 16
  fork : u64At m a.view < 8

/-- The topic is local to Lantern. ETHLIB requires the Gloas lower bound on
the fork carried by a decoded proposer preferences message. -/
def operationFork (validation : EthLib.Base.Fork) : EthLib.Base.Fork :=
  if .glamsterdam ≤ validation then validation else .glamsterdam

theorem available (validation : EthLib.Base.Fork) :
    EthLib.Base.Fork.glamsterdam ≤ operationFork validation := by
  unfold operationFork
  split
  · assumption
  · decide

def preferences {p : EthLib.Consensus.Preset} (v : EthLib.Base.Fork)
    (signed : EthLib.Consensus.SignedProposerPreferences) :
    EthLib.Consensus.GossipMessage p (operationFork v) :=
  .proposerPreferences (available v) signed

def reference (validation topic : Nat) : Nat :=
  if topic = 17 then
    (AppFork.number (operationFork (forkToEthLib (NodeForkLimit.fork validation)))).getD validation
  else validation

def ref (m : Memory) (a : Args) :=
  reference (SeenSize.ethRead m a.view 8) (SeenSize.ethRead m (a.view + 8) 8)

def select (v topic : BitVec 64) :=
  if topic = 17 then (if (7 : BitVec 64) < v then v else 7) else v

def pick (m : Memory) (a : Args) :=
  select (addr (u64At m a.view)) (addr (u64At m (a.view + 8)))

def room (m : Memory) (a : Args) := (pick m a).toNat

private theorem lower (v : Fin 8) :
    (AppFork.number (operationFork (forkToEthLib (NodeForkLimit.fork v.val)))).getD v.val = 7 :=
  by decide +revert

theorem select_eq (v topic : Nat) (hv : v < 8) (ht : topic < 2^64) :
    reference v topic = (select (addr v) (addr topic)).toNat := by
  have h : addr topic = 17 ↔ topic = 17 := by
    rw [← BitVec.toNat_inj, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ht]
    rfl
  have hv' : (addr v).toNat = v := Nat.mod_eq_of_lt (by omega)
  have le : ¬ (7 : BitVec 64) < addr v := by
    rw [BitVec.lt_def, hv']
    change ¬7 < v
    omega
  simp only [reference, select, h, ite_eq_right le]
  split
  · exact lower ⟨v,hv⟩
  · exact hv'.symm

theorem ref_eq {m : Memory} {a : Args} (he : Entry m a) : ref m a = room m a := by
  rw [ref, SeenSize.ethRead_eq, SeenSize.ethRead_eq]
  exact select_eq _ _ he.fork (SeenSize.u64At_lt m (a.view + 8))

def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧ HoldsU64 m' a.out (ref m a)

theorem result_iff {m : Memory} {a : Args} {status : Nat} {m' : Memory} (he : Entry m a) :
    result m a status m' ↔ status = Status.OK ∧ HoldsU64 m' a.out (room m a) := by
  rw [result, ref_eq he]

def spec : Spec Args where
  name := "lantern_node_op_fork"
  entry := Entry
  readable := fun _ a x => Within a.view 16 x
  writable := fun _ a x => Within a.out 8 x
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
  have hz : status = Status.OK := h.1
  rw [hz]
  decide

abbrev ControlTrace (machine : Machine Args)
    (executed : machine.Env → machine.Final → List Address → Prop) : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Address), Entry m₁ a → Entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    executed e₁ f₁ pcs₁ → executed e₂ f₂ pcs₂ → pcs₁ = pcs₂

end Lantern.Reference.NodeOpFork
