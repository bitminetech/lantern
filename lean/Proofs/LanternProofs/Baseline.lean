import LanternReference.Common

/-!
Shared memory, authority, borrow/interference, trace, and baseline proof predicates
for `lantern` (`ARCHITECTURE.md` section 8). Aligns with `asm-crypto`'s `Crypto.Baseline`
and `asm-discv5`'s `Discv5.Baseline`.
-/
namespace Lantern.Baseline

export Lantern.Reference (Address Memory Region Authority)

structure Trace where
  fetches : List Address
  reads : List Address
  writes : List Address
  stackPointers : List Address
  deriving DecidableEq

def PreservedOutside (before after : Memory) (output stack : Region) : Prop :=
  ∀ address, ¬output.Contains address → ¬stack.Contains address → after address = before address

/-- An external scheduler/peer step preserves the bytes borrowed by this call. -/
def Preserves (footprint : Address → Prop) (external : Nat → Memory → Memory) : Prop :=
  ∀ tick memory address, footprint address → external tick memory address = memory address

/-- Shared and exclusive memory borrow scope of one call (`ARCHITECTURE.md` section 6). -/
structure BorrowScope where
  shared : Address → Prop
  exclusive : Address → Prop

def BorrowScope.protected (scope : BorrowScope) (p : Address) : Prop :=
  scope.shared p ∨ scope.exclusive p

/-- Abstract memory/permission observation event. -/
structure AccessEvent where
  reads : Address → Prop
  writes : Address → Prop
  releases : Address → Prop
  changesProtection : Address → Prop

def CallAccess (scope : BorrowScope) (event : AccessEvent) : Prop :=
  (∀ p, event.reads p → scope.protected p) ∧
  (∀ p, event.writes p → scope.exclusive p) ∧
  (∀ p, ¬event.releases p) ∧ (∀ p, ¬event.changesProtection p)

def EnvironmentAccess (scope : BorrowScope) (event : AccessEvent) : Prop :=
  (∀ p, scope.exclusive p → ¬event.reads p) ∧
  (∀ p, scope.protected p → ¬event.writes p) ∧
  (∀ p, scope.protected p → ¬event.releases p) ∧
  (∀ p, scope.protected p → ¬event.changesProtection p)

def DataRace (left right : AccessEvent) : Prop :=
  ∃ p, (left.writes p ∧ (right.reads p ∨ right.writes p)) ∨
    (right.writes p ∧ (left.reads p ∨ left.writes p))

theorem borrow_accesses_race_free (scope : BorrowScope) (call environment : AccessEvent)
    (localAccess : CallAccess scope call) (externalAccess : EnvironmentAccess scope environment) :
    ¬DataRace call environment := by
  rintro ⟨p, (⟨write, read | writeOther⟩ | ⟨writeOther, read | write⟩)⟩
  · exact externalAccess.1 p (localAccess.2.1 p write) read
  · exact externalAccess.2.1 p (Or.inr (localAccess.2.1 p write)) writeOther
  · exact externalAccess.2.1 p (localAccess.1 p read) writeOther
  · exact externalAccess.2.1 p (Or.inr (localAccess.2.1 p write)) writeOther

/-- Preserved capability/byte view across environment steps. -/
def KeepsBorrowed {Cell : Type} (scope : BorrowScope) (before after : Address → Cell) : Prop :=
  ∀ p, scope.protected p → after p = before p

theorem KeepsBorrowed.refl {Cell : Type} (scope : BorrowScope) (memory : Address → Cell) :
    KeepsBorrowed scope memory memory := fun _ _ => rfl

theorem KeepsBorrowed.trans {Cell : Type} {scope : BorrowScope} {a b c : Address → Cell}
    (first : KeepsBorrowed scope a b) (second : KeepsBorrowed scope b c) :
    KeepsBorrowed scope a c :=
  fun p hp => (second p hp).trans (first p hp)

/-- Borrow scope induced by a `Lantern.Contract.Spec`. -/
def contractBorrow {Args : Type} (spec : Lantern.Contract.Spec Args)
    (m : Memory) (a : Args) : BorrowScope :=
  ⟨spec.readable m a, fun p => spec.writable m a p ∨ spec.resourceFootprint m a p⟩

/-- Target-level requirements record covering all 7 guarantee groups of
`ARCHITECTURE.md` section 8 (used for OS shell functions or custom boundary profiles). -/
structure TargetRequirements where
  image : List UInt8
  reference : Prop
  statePreservation : Prop
  memorySafety : Prop
  callsAndConcurrency : Prop
  termination : Prop
  confidentiality : Prop
  effects : Prop

structure TargetEqual (r : TargetRequirements) : Prop where
  reference : r.reference
  statePreservation : r.statePreservation
  memorySafety : r.memorySafety
  callsAndConcurrency : r.callsAndConcurrency
  termination : r.termination
  confidentiality : r.confidentiality
  effects : r.effects

end Lantern.Baseline
