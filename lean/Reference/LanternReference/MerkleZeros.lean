import LanternReference.EpochReset
import LanternReference.AppendPendingDeposit
import EthLib.Consensus.DepositTree

namespace Lantern.Reference.MerkleZeros

open Lantern.Models Lantern.Contract
export EpochReset (Write)
export GetCurrentEpoch (u64At_lt)

structure Args where
  table : Nat
  out : Nat
  deriving Repr, DecidableEq

def argsList (a : Args) := [a.table,a.out]

/-- The Phase 0 initializer passes the first forty SSZ zero roots in level order.
The linked check resolves the constant pointer and verifies all 1280 bytes. -/
def rootByte (i : Nat) : UInt8 :=
  (EthLib.Consensus.DepositMerkleTree.zeroNode (i / 32))[i % 32]'(by omega)

def ZeroRoots (m : Memory) (base : Nat) : Prop :=
  ∀ i < 1280, byteAt m (base+i) = rootByte i

structure Entry (m : Memory) (a : Args) : Prop where
  tableFit : Fits a.table 1280
  tableAligned : a.table % 8 = 0
  outFit : Fits a.out 1280
  outAligned : a.out % 8 = 0
  apart : Apart a.out 1280 a.table 1280
  constants : ZeroRoots m a.table

def Readable (a : Args) (q : Address) := Within a.table 1280 q
def Writable (a : Args) (q : Address) := Within a.out 1280 q

def result (_ : Memory) (a : Args) (status : Nat) (f : Memory) : Prop :=
  status = 0 ∧ ZeroRoots f a.out

def Post (m : Memory) (a : Args) (status : Nat) (f : Memory) :=
  result m a status f ∧ ∀ q, ¬Writable a q → f q = m q

def spec : Spec Args where
  name := "lantern_merkle_zeros"
  entry := Entry
  readable := fun _ a => Readable a
  writable := fun _ a => Writable a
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
  intro m a status f _ _ h
  change result m a status f at h
  rw [h.1]
  decide

abbrev ControlTrace (machine : Machine Args)
    (executed : machine.Env → machine.Final → List Address → Prop) : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Address), Entry m₁ a → Entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    executed e₁ f₁ pcs₁ → executed e₂ f₂ pcs₂ → pcs₁ = pcs₂

end Lantern.Reference.MerkleZeros
