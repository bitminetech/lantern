import LanternReference.CheckpointCall
import LanternReference.ConsensusEquality

namespace Lantern.Reference.CheckpointIs

open Lantern.Models Lantern.Contract
export Ancestor (Args argsList index target offset row height parent missing start stride root View Represents)
export CheckpointBlock (high scaled)

def Readable (a : Args) (q : Address) :=
  Within a.store a.extent q ∨ Within a.node 8 q ∨ Within a.slot 40 q

def Writable (a : Args) (q : Address) := Within a.out 8 q

/-- The slot pointer here refers to the entire checkpoint, starting with its epoch. -/
structure Entry (m : Memory) (a : Args) : Prop where
  storeFit : Fits a.store a.extent
  storeAligned : a.store % 8 = 0
  nodeFit : Fits a.node 8
  nodeAligned : a.node % 8 = 0
  slotFit : Fits a.slot 40
  slotAligned : a.slot % 8 = 0
  outFits : Fits a.out 8
  outAligned : a.out % 8 = 0
  apartStore : Apart a.out 8 a.store a.extent
  apartNode : Apart a.out 8 a.node 8
  apartSlot : Apart a.out 8 a.slot 40
  extent : u64At m a.store = a.extent
  blocks : u64At m (a.store+264) = start
  count : u64At m (a.store+272) = a.size
  room : offset a a.size ≤ a.extent
  current : index m a < a.size
  order : ∀ i, i < a.size → parent m a i = missing ∨ parent m a i < i

def matchesRoot (m : Memory) (a : Args) (i : Nat) :=
  if root m a i = ConsensusEquality.root m (a.slot+8) then 1 else 0

def ref (m : Memory) (a : Args) : Nat × Option Nat :=
  match CheckpointBlock.ref m a with
  | .error _ => (Status.INVALID_OVERFLOW, none)
  | .ok none => (Status.INVALID_UNKNOWN_BLOCK, none)
  | .ok (some (j,_)) => (Status.OK, some (matchesRoot m a j))

def Agrees (m : Memory) (a : Args) (st : View a) : Prop :=
  let actual := st.getCheckpointBlock (root m a (index m a)) (UInt64.ofNat (target m a))
  match actual with
  | .ok r => ref m a = (Status.OK, some (if r = ConsensusEquality.root m (a.slot+8) then 1 else 0))
  | .error (.arith _) => ref m a = (Status.INVALID_OVERFLOW, none)
  | .error (.unknownBlock _) => ref m a = (Status.INVALID_UNKNOWN_BLOCK, none)
  | .error _ => False

theorem agrees {m : Memory} {a : Args} (he : Entry m a) (st : View a) (hs : Represents m a st) :
    Agrees m a st := by
  have h := CheckpointBlock.agreesOrdered he.order he.current st hs
  unfold CheckpointBlock.Agrees at h
  unfold Agrees ref
  dsimp only at h ⊢
  cases eq : CheckpointBlock.ref m a with
  | error err => simp only [eq] at h; rw [h]
  | ok ans =>
    cases ans with
    | none =>
      simp only [eq] at h
      obtain ⟨r, hr⟩ := h
      rw [hr]
    | some x =>
      obtain ⟨j,q⟩ := x
      simp only [eq] at h
      rw [h]
      rfl

def result (m : Memory) (a : Args) (status : Nat) (f : Memory) : Prop :=
  status = (ref m a).1 ∧
    (∀ v, (ref m a).2 = some v → v ≤ 1 ∧ HoldsU64 f a.out v) ∧
    (status ≠ 0 → ∀ x, Writable a x → f x = m x) ∧
    ∀ st : View a, Represents m a st → Agrees m a st

def spec : Spec Args where
  name := "lantern_checkpoint_is"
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
  intro m a s f _ _ h
  have hs : s = (ref m a).1 := h.1
  rw [hs]
  unfold ref
  split <;> simp [Status.OK,Status.INVALID_OVERFLOW,Status.INVALID_UNKNOWN_BLOCK,Status.BUFFER_TOO_SMALL]

abbrev ControlTrace (machine : Machine Args)
    (executed : machine.Env → machine.Final → List Address → Prop) : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Address), Entry m₁ a → Entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    executed e₁ f₁ pcs₁ → executed e₂ f₂ pcs₂ → pcs₁ = pcs₂

end Lantern.Reference.CheckpointIs
