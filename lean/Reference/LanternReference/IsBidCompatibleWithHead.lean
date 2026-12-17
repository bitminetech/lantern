import LanternReference.SeenSize
import EthLib.Consensus.Gossip.Bid

namespace Lantern.Reference.IsBidCompatibleWithHead

open Lantern.Models Lantern.Contract
open EthLib.Base

structure Args where
  preset : Preset
  view : Nat
  out : Nat
  parent : Bool
  payload : Bool
  adjacent : Bool
  late : Bool
  equiv : Bool
  head : Bool
  full : Bool
  block : Bool
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.view,a.out]

structure Entry (m : Memory) (a : Args) : Prop where
  viewFit : Fits a.view 64
  outFit : Fits a.out 8
  viewAligned : a.view % 8 = 0
  outAligned : a.out % 8 = 0
  apart : Apart a.out 8 a.view 64
  parentEq : u64At m a.view = a.parent.toNat
  payloadEq : u64At m (a.view+8) = a.payload.toNat
  adjacentEq : u64At m (a.view+16) = a.adjacent.toNat
  lateEq : u64At m (a.view+24) = a.late.toNat
  equivEq : u64At m (a.view+32) = a.equiv.toNat
  headEq : u64At m (a.view+40) = a.head.toNat
  fullEq : u64At m (a.view+48) = a.full.toNat
  blockEq : u64At m (a.view+56) = a.block.toNat

def Readable (a : Args) (q : Address) := Within a.view 64 q
def Writable (a : Args) (q : Address) := Within a.out 8 q

def decision (a : Args) : Bool :=
  if a.parent && a.payload then a.adjacent && (a.late || a.equiv)
  else a.head && (if a.full then a.block else a.payload)

section
open EthLib.Consensus

/-- Resolve the store lookups and the bid's root and hash comparisons. The
    reorg path does not require a full-head decision, and only an adjacent
    reorg can depend on the late and equivocation results. -/
theorem agrees {p : EthLib.Consensus.Preset} {f : EthLib.Base.Fork}
    (store : Store p f) (cfg : Config) (g : .glamsterdam ≤ f)
    (bid : ExecutionPayloadBid p f) (node : ForkChoiceNode) (b : BeaconBlock p f) (a : Args)
    (head : store.getHead cfg = .ok node) (found : store.block node.root = .ok b)
    (parent : (bid.parentBlockRoot == b.parentRoot) = a.parent)
    (payload : (bid.parentBlockHash == (b.body.signedExecutionPayloadBid g).message.parentBlockHash)
      = a.payload)
    (reorg : (a.parent && a.payload) = true → ∃ n late equiv,
      Uint64.addChecked b.slot 1 = .ok n ∧ (n == bid.slot) = a.adjacent ∧
      store.isHeadLate node.root = .ok late ∧ store.isProposerEquivocation node.root = .ok equiv ∧
      (a.adjacent = true → late = a.late ∧ (late = false → equiv = a.equiv)))
    (direct : (a.parent && a.payload) = false →
      (bid.parentBlockRoot == node.root) = a.head ∧ (a.head = true →
        store.shouldBuildOnFull g node bid.slot = .ok a.full ∧ (a.full = true →
          (bid.parentBlockHash == (b.body.signedExecutionPayloadBid g).message.blockHash) = a.block))) :
    store.isBidCompatibleWithHead cfg g bid = .ok (decision a) := by
  unfold Store.isBidCompatibleWithHead decision
  simp only [head,found,Bind.bind,Except.bind,payload,parent,pure,Except.pure]
  cases h : a.parent && a.payload
  · obtain ⟨root,hf⟩ := direct h
    simp only [Bool.false_eq_true, ↓reduceIte, bne, root]
    cases hs : a.head
    · rfl
    obtain ⟨built,hash⟩ := hf hs
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, built, Bool.true_and]
    cases full : a.full
    · rfl
    simp [hash full]
  · obtain ⟨n,late,equiv,hn,adj,hl,he,flags⟩ := reorg h
    simp only [↓reduceIte, hn, Except.mapError, hl, he, adj]
    cases same : a.adjacent
    · rfl
    obtain ⟨l,e⟩ := flags same
    cases v : late
    · rw [← l,← e v,v]
    · rw [← l,v]; rfl
end

def result (_ : Memory) (a : Args) (status : Nat) (f : Memory) : Prop :=
  status = Status.OK ∧ HoldsU64 f a.out (decision a).toNat

def Post (m : Memory) (a : Args) (status : Nat) (f : Memory) :=
  result m a status f ∧ ∀ q, ¬Writable a q → f q = m q

def spec : Spec Args where
  name := "lantern_is_bid_compatible_with_head"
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

end Lantern.Reference.IsBidCompatibleWithHead
