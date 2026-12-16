import LanternReference.CheckpointCall
import LanternReference.ConsensusEquality

namespace Lantern.Reference.GetCheckpointBlock

open Lantern.Models Lantern.Contract
export Ancestor (Args argsList target offset row height parent missing start stride root View)
export CheckpointBlock (high scaled)

def Readable (a : Args) (q : Address) :=
  Within a.store a.extent q ∨ Within a.node 32 q ∨ Within a.slot 8 q

def Writable (a : Args) (q : Address) := Within a.out 32 q

/-- The node argument holds a 32-byte root. The slot argument holds an epoch. -/
structure Entry (m : Memory) (a : Args) : Prop where
  storeFit : Fits a.store a.extent
  storeAligned : a.store % 8 = 0
  nodeFit : Fits a.node 32
  nodeAligned : a.node % 8 = 0
  slotFit : Fits a.slot 8
  slotAligned : a.slot % 8 = 0
  outFits : Fits a.out 32
  outAligned : a.out % 8 = 0
  apartStore : Apart a.out 32 a.store a.extent
  apartNode : Apart a.out 32 a.node 32
  apartSlot : Apart a.out 32 a.slot 8
  extent : u64At m a.store = a.extent
  blocks : u64At m (a.store+264) = start
  count : u64At m (a.store+272) = a.size
  room : offset a a.size ≤ a.extent
  order : ∀ i, i < a.size → parent m a i = missing ∨ parent m a i < i

def query (m : Memory) (a : Args) := ConsensusEquality.root m a.node

/-- Find the newest matching row in a prefix of the store. -/
def lookup (m : Memory) (a : Args) : Nat → Option Nat
  | 0 => none
  | n+1 => if root m a n = query m a then some n else lookup m a n

theorem found {m : Memory} {a : Args} {n i : Nat} (h : lookup m a n = some i) :
    i < n ∧ root m a i = query m a := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    rw [lookup] at h
    split at h
    · cases h; exact ⟨Nat.lt_succ_self _,by assumption⟩
    · exact ⟨Nat.lt_succ_of_lt (ih h).1,(ih h).2⟩

theorem absent {m : Memory} {a : Args} {n : Nat} (h : lookup m a n = none) :
    ∀ i, i < n → root m a i ≠ query m a := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    rw [lookup] at h
    split at h
    · contradiction
    next ne =>
      intro i hi
      by_cases atEnd : i = n
      · exact atEnd ▸ ne
      exact ih h i (by omega)

/-- An ETHLIB view has all the same rows, with no additional block keys. -/
def Represents (m : Memory) (a : Args) (st : View a) :=
  Ancestor.Represents m a st ∧
    ∀ r, st.blocks[r]? ≠ none → ∃ i, i < a.size ∧ root m a i = r

def ref (m : Memory) (a : Args) : Nat × Option Nat :=
  match CheckpointBlock.raw m a with
  | .error _ => (Status.INVALID_OVERFLOW, none)
  | .ok slot =>
    match (lookup m a a.size).bind (fun i => CheckpointBlock.visit m a slot a.size i 2) with
    | none => (Status.INVALID_UNKNOWN_BLOCK, none)
    | some (j,_) => (Status.OK, some j)

def Agrees (m : Memory) (a : Args) (st : View a) : Prop :=
  match st.getCheckpointBlock (query m a) (UInt64.ofNat (target m a)) with
  | .ok r => ∃ j, ref m a = (Status.OK, some j) ∧ root m a j = r
  | .error (.arith _) => ref m a = (Status.INVALID_OVERFLOW, none)
  | .error (.unknownBlock _) => ref m a = (Status.INVALID_UNKNOWN_BLOCK, none)
  | .error _ => False

set_option maxHeartbeats 1500000 in
theorem agrees {m : Memory} {a : Args} (he : Entry m a) (st : View a) (hs : Represents m a st) :
    Agrees m a st := by
  unfold Agrees ref
  rw [EthLib.Consensus.Store.getCheckpointBlock]
  unfold CheckpointBlock.raw
  cases hx : EthLib.Consensus.computeStartSlotAtEpoch (StoreSize.parameters a.preset)
      (UInt64.ofNat (target m a)) with
  | error err => rfl
  | ok slot =>
    simp only [Except.mapError,bind,Except.bind,pure,Except.pure]
    cases hl : lookup m a a.size with
    | none =>
      have miss : st.blocks[query m a]? = none := by
        apply Classical.byContradiction
        intro ne
        obtain ⟨i,hi,eq⟩ := hs.2 _ ne
        exact absent hl i hi eq
      have empty : st.getAncestor ⟨query m a,.pending⟩ slot = .error (.unknownBlock (query m a)) := by
        rw [EthLib.Consensus.Store.getAncestor]
        split
        · rfl
        next b hb => rw [miss] at hb; contradiction
      erw [empty]
      rfl
    | some i =>
      have live := (found hl).1
      have out := CheckpointBlock.correspondsAt he.order st hs.1 slot a.size i 2 live live
      unfold CheckpointBlock.Traversal at out
      dsimp only [Ancestor.asNode] at out
      rw [(found hl).2] at out
      cases hv : CheckpointBlock.visit m a slot a.size i 2 with
      | none =>
        rw [hv] at out
        obtain ⟨r,miss⟩ := out
        erw [miss]
        simp [hv]
      | some x =>
        obtain ⟨j,q⟩ := x
        rw [hv] at out
        erw [out]
        exact ⟨j,by simp [hv],rfl⟩

def result (m : Memory) (a : Args) (status : Nat) (f : Memory) : Prop :=
  status = (ref m a).1 ∧
  (∀ j, (ref m a).2 = some j → ConsensusEquality.root f a.out = root m a j) ∧
  (status ≠ 0 → f = m) ∧
  ∀ st : View a, Represents m a st → Agrees m a st

def spec : Spec Args where
  name := "lantern_get_checkpoint_block"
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
  split <;> try split
  all_goals simp [Status.OK,Status.INVALID_OVERFLOW,Status.INVALID_UNKNOWN_BLOCK,Status.BUFFER_TOO_SMALL]

abbrev ControlTrace (machine : Machine Args)
    (executed : machine.Env → machine.Final → List Address → Prop) : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Address), Entry m₁ a → Entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    executed e₁ f₁ pcs₁ → executed e₂ f₂ pcs₂ → pcs₁ = pcs₂

end Lantern.Reference.GetCheckpointBlock
