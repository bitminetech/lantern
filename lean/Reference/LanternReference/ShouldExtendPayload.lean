import LanternReference.SeenSize
import EthLib.Consensus.ForkChoice.PayloadVotes

namespace Lantern.Reference.ShouldExtendPayload

open Lantern.Models Lantern.Contract
open EthLib.Base

structure Args where
  preset : Preset
  view : Nat
  out : Nat
  verified : Bool
  timely : Bool
  available : Bool
  child : Bool
  full : Bool
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.view,a.out]

structure Entry (m : Memory) (a : Args) : Prop where
  viewFit : Fits a.view 40
  outFit : Fits a.out 8
  viewAligned : a.view % 8 = 0
  outAligned : a.out % 8 = 0
  apart : Apart a.out 8 a.view 40
  verifiedEq : u64At m a.view = a.verified.toNat
  timelyEq : u64At m (a.view+8) = a.timely.toNat
  availableEq : u64At m (a.view+16) = a.available.toNat
  childEq : u64At m (a.view+24) = a.child.toNat
  fullEq : u64At m (a.view+32) = a.full.toNat

def Readable (a : Args) (q : Address) := Within a.view 40 q
def Writable (a : Args) (q : Address) := Within a.out 8 q

def decision (a : Args) : Bool :=
  a.verified && ((a.timely && a.available) || (!a.child || a.full))

section
open EthLib.Consensus

/-- On a previous-slot Gloas block the two affirmative committee lookups and
    the boosted block's parent facts suffice. No boost lookup is required when
    both votes pass, and an unverified payload requires no votes at all. -/
theorem agrees {p : EthLib.Consensus.Preset} {f : EthLib.Base.Fork}
    (store : Store p f) (cfg : Config) (g : .glamsterdam ≤ f) (preHeze : ¬ .hegota ≤ f)
    (root : Root) (block : BeaconBlock p f) (current : UInt64) (a : Args)
    (found : store.block root = .ok block)
    (next : Uint64.addChecked block.slot 1 = .ok current)
    (slot : store.getCurrentSlot cfg = .ok current)
    (verified : store.isPayloadVerified g root = a.verified)
    (timely : a.verified = true → store.payloadTimeliness g root true = .ok a.timely)
    (available : a.verified = true → store.payloadDataAvailability g root true = .ok a.available)
    (boost : a.verified = true → (a.timely && a.available) = false →
      if store.proposerBoostRoot = Vector.replicate 32 0 then a.child = false
      else ∃ b, store.block store.proposerBoostRoot = .ok b ∧
        (a.child = true ↔ b.parentRoot = root) ∧
        (a.child = true → store.isParentNodeFull b = .ok a.full)) :
    store.shouldExtendPayload cfg g root = .ok (decision a) := by
  unfold Store.shouldExtendPayload decision
  simp only [found, Bind.bind, Except.bind, next, Except.mapError, slot, ne_eq, not_true_eq_false,
    ↓reduceIte, verified, preHeze, pure, Except.pure]
  cases hv : a.verified
  · rfl
  simp only [timely hv, available hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    Bool.true_and]
  cases votes : a.timely && a.available
  · specialize boost hv votes
    split at boost
    · next h => simp [h,boost]
    · next h =>
      obtain ⟨b,hb,hc,hf⟩ := boost
      simp only [h, ↓reduceIte, hb, Bool.false_or]
      by_cases parent : b.parentRoot = root
      · simp [parent,hc.mpr parent,hf (hc.mpr parent)]
      · have no : a.child = false := Bool.eq_false_iff.mpr (mt hc.mp parent)
        simp [parent,no]
  · rfl
end

def result (_ : Memory) (a : Args) (status : Nat) (f : Memory) : Prop :=
  status = Status.OK ∧ HoldsU64 f a.out (decision a).toNat

def Post (m : Memory) (a : Args) (status : Nat) (f : Memory) :=
  result m a status f ∧ ∀ q, ¬Writable a q → f q = m q

def spec : Spec Args where
  name := "lantern_should_extend_payload"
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

end Lantern.Reference.ShouldExtendPayload
