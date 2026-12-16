import LanternReference.AncestorCall
import LanternReference.ComputeStartSlotAtEpoch

namespace Lantern.Reference.CheckpointBlock

open Lantern.Models Lantern.Contract
open EthLib.Consensus (Store ForkChoiceNode PayloadStatus Root)
export Ancestor (Args)
open Ancestor (argsList index payload target missing height parent inherited code root
  asStatus asNode View Represents Answer Readable Writable)

-- The third pointer supplies the epoch. The callee receives a pointer
-- to the computed slot instead. Both nodes have a pending field on input.
structure Entry (m : Memory) (a : Args) : Prop extends Ancestor.Entry m a where
  pendingNode : payload m a = 2

def raw (m : Memory) (a : Args) :=
  EthLib.Consensus.computeStartSlotAtEpoch (StoreSize.parameters a.preset)
    (UInt64.ofNat (target m a))

def visit (m : Memory) (a : Args) (atSlot : UInt64) : Nat → Nat → Nat → Answer
  | 0, _, _ => none
  | fuel+1, i, p =>
    if height m a i ≤ atSlot.toNat then some (i,p)
    else if parent m a i = missing then none
    else visit m a atSlot fuel (parent m a i) (inherited m a i)

def ref (m : Memory) (a : Args) := (raw m a).map fun slot =>
  visit m a slot a.size (index m a) 2

def Agrees (m : Memory) (a : Args) (st : View a) : Prop :=
  let actual := st.getCheckpointBlock (root m a (index m a)) (UInt64.ofNat (target m a))
  match ref m a with
  | .error err => actual = .error (.arith err)
  | .ok none => ∃ r, actual = .error (.unknownBlock r)
  | .ok (some (j,_)) => actual = .ok (root m a j)

def expected (m : Memory) (a : Args) :=
  match ref m a with
  | .error _ => Status.INVALID_OVERFLOW
  | .ok x => code x

def result (m : Memory) (a : Args) (status : Nat) (f : Memory) : Prop :=
  status = expected m a ∧
    (∀ j q, ref m a = .ok (some (j,q)) → j < a.size ∧ q ≤ 2 ∧
      HoldsU64 f a.out j ∧ HoldsU64 f (a.out+8) q) ∧
    (status ≠ 0 → ∀ x, Writable a x → f x = m x) ∧
    ∀ st : View a, Represents m a st → Agrees m a st

def spec : Spec Args where
  name := "lantern_checkpoint_block"
  entry := Entry
  readable := fun _ a => Readable a
  writable := fun _ a => Writable a
  state := fun _ _ _ => False
  resourceFootprint := fun _ _ _ => False
  result := result
  sufficient := fun _ _ => True
  secret := fun _ _ _ => False
  callees := ["lantern_ancestor"]
  effects := fun _ _ _ es => es = []
  stackBound isa m a := 32 + Ancestor.spec.stackBound isa m a

private def Traversal (m : Memory) (a : Args) (st : View a) (atSlot : UInt64) (i p : Nat) (answer : Answer) : Prop :=
  let actual := st.getAncestor (asNode m a i p) atSlot
  match answer with
  | some (j,q) => actual = .ok (asNode m a j q)
  | none => ∃ r, actual = .error (.unknownBlock r)

private theorem step {a : Args} (st : View a) (n : ForkChoiceNode) (slot : UInt64)
    (block : EthLib.Consensus.BeaconBlock (StoreSize.parameters a.preset) (forkToEthLib a.fork))
    (h : st.blocks[n.root]? = some block) :
    st.getAncestor n slot =
      if block.slot ≤ slot then .ok n
      else match st.blocks[block.parentRoot]? with
      | none => .error (.unknownBlock block.parentRoot)
      | some prev => if prev.slot < block.slot then
          st.getAncestor ⟨block.parentRoot, Store.parentPayloadStatus block prev⟩ slot
        else .error (.parentSlotNotLower n.root) := by
  rw [Store.getAncestor]
  split
  · next bad => rw [h] at bad; contradiction
  next b hb =>
    rw [h] at hb
    cases hb
    split
    · rfl
    · split
      · next hn => rw [hn];rfl
      · next prev hf => rw [hf]; by_cases hlt : prev.slot < block.slot <;> simp only [hlt,↓reduceDIte,↓reduceIte] <;> rfl

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1200000 in
private theorem correspondsAt {m : Memory} {a : Args}
    (order : ∀ i, i < a.size → parent m a i = missing ∨ parent m a i < i) (st : View a) (hs : Represents m a st)
    (atSlot : UInt64) (fuel i p : Nat) (live : i < a.size) (enough : i < fuel) :
    Traversal m a st atSlot i p (visit m a atSlot fuel i p) := by
  induction fuel generalizing i p with
  | zero => omega
  | succ fuel ih =>
    have rowData := hs i live
    let block := Classical.choose rowData
    have lookup := (Classical.choose_spec rowData).1
    have slot := (Classical.choose_spec rowData).2.1
    have lost := (Classical.choose_spec rowData).2.2.1
    have edge := (Classical.choose_spec rowData).2.2.2
    unfold Traversal
    dsimp only
    rw [visit,step (a := a) st (asNode m a i p) atSlot block lookup]
    simp only [block,asNode,UInt64.le_iff_toNat_le,slot]
    by_cases stop : height m a i ≤ atSlot.toNat
    · simp [stop]
    simp only [ite_eq_right stop]
    by_cases gone : parent m a i = missing
    · simp only [ite_eq_left gone,lost gone]; exact ⟨_,rfl⟩
    have key := (edge gone).1
    obtain ⟨prev,found,lower,hp⟩ := (edge gone).2
    have lt := (order i live).resolve_left gone
    have next := ih (parent m a i) (inherited m a i) (by omega) (by omega)
    rw [ite_eq_right gone, found]
    simp only [lower,↓reduceIte,hp]
    rw [key]
    exact next



theorem agreesOrdered {m : Memory} {a : Args}
    (order : ∀ i, i < a.size → parent m a i = missing ∨ parent m a i < i)
    (current : index m a < a.size) (st : View a) (hs : Represents m a st) :
    Agrees m a st := by
  unfold Agrees ref
  dsimp only
  rw [Store.getCheckpointBlock]
  unfold raw
  cases hx : EthLib.Consensus.computeStartSlotAtEpoch (StoreSize.parameters a.preset)
      (UInt64.ofNat (target m a)) with
  | error err => rfl
  | ok slot =>
    have out := correspondsAt order st hs slot a.size _ 2 current current
    unfold Traversal at out
    dsimp only at out
    cases hv : visit m a slot a.size (index m a) 2 with
    | none =>
      rw [hv] at out
      obtain ⟨root,miss⟩ := out
      simp only [Except.map,Except.mapError,bind,Except.bind,pure,Except.pure,hv]
      refine ⟨root,?_⟩
      erw [miss]
    | some x =>
      obtain ⟨j,q⟩ := x
      rw [hv] at out
      simp only [Except.map,Except.mapError,bind,Except.bind,pure,Except.pure,hv]
      erw [out] <;> rfl

theorem agrees {m : Memory} {a : Args} (he : Entry m a) (st : View a) (hs : Represents m a st) :
    Agrees m a st := agreesOrdered he.order he.current st hs

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a s f _ _ h
  have eq : s = expected m a := h.1
  rw [eq]
  unfold expected
  cases ref m a with
  | error => exact (show Status.INVALID_OVERFLOW ≠ Status.BUFFER_TOO_SMALL by decide)
  | ok x => cases x <;> simp [code,Status.OK,Status.INVALID_UNKNOWN_BLOCK,Status.BUFFER_TOO_SMALL]

abbrev ControlTrace (machine : Machine Args)
    (executed : machine.Env → machine.Final → List Address → Prop) : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Address), Entry m₁ a → Entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    executed e₁ f₁ pcs₁ → executed e₂ f₂ pcs₂ → pcs₁ = pcs₂

end Lantern.Reference.CheckpointBlock
