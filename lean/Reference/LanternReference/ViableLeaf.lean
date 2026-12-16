import LanternReference.FinalizedIsAncestor
import LanternReference.ComputeEpochAtSlot
import EthLib.Consensus.ForkChoice.Head

namespace Lantern.Reference.ViableLeaf

open Lantern.Models Lantern.Contract
open EthLib.Consensus (Store Config Checkpoint)
export Ancestor (index target offset row height parent missing start stride root View)
export CheckpointBlock (high scaled)

set_option maxHeartbeats 900000

/-- The inherited slot address designates the finalized checkpoint in the store.
    The separate epoch pointer is the current store epoch supplied by filter_tree. -/
structure Args extends Ancestor.Args where
  epoch : Nat
  deriving DecidableEq, Repr

instance : Coe Args Ancestor.Args := ⟨Args.toArgs⟩

def argsList (a : Args) := [a.store,a.node,a.epoch,a.out]

def Readable (a : Args) (q : Address) :=
  Within a.store a.extent q ∨ Within a.node 8 q ∨ Within a.slot 40 q ∨ Within a.epoch 8 q

def Writable (a : Args) (q : Address) := Within a.out 8 q

structure Entry (m : Memory) (a : Args) : Prop extends CheckpointIs.Entry m a.toArgs where
  finalized : a.slot = a.store + 64
  gloas : a.fork = .gloas
  epochFit : Fits a.epoch 8
  epochAligned : a.epoch % 8 = 0
  apartEpoch : Apart a.out 8 a.epoch 8

def now (m : Memory) (a : Args) := u64At m a.epoch
def justified (m : Memory) (a : Args) := u64At m (a.store+24)
def blockEpoch (m : Memory) (a : Args) :=
  ComputeEpochAtSlot.ref a.preset (height m a (index m a))
def realized (m : Memory) (a : Args) := u64At m (row a (index m a)+88)
def pulled (m : Memory) (a : Args) := u64At m (row a (index m a)+128)
def source (m : Memory) (a : Args) :=
  if blockEpoch m a < now m a then pulled m a else realized m a

def check (current stored vote : Nat) : Option Nat :=
  if stored = 0 then some 1
  else if vote = stored then some 1
  else if vote + 2 < 2^64 then some (if current ≤ vote + 2 then 1 else 0)
  else none

def eligible (m : Memory) (a : Args) := check (now m a) (justified m a) (source m a)

def combine (j epoch same : Nat) := if epoch = 0 then j else if same = 1 then j else 0

def ref (m : Memory) (a : Args) : Nat × Option Nat :=
  match eligible m a with
  | none => (Status.INVALID_OVERFLOW,none)
  | some j =>
    let r := CheckpointIs.ref m a
    (r.1, r.2.map (combine j (target m a)))

/-- The cached justified epochs are projections of the corresponding ETHLIB
    state and unrealized justification. The input epoch was computed by the caller. -/
structure Represents (m : Memory) (a : Args) (config : Config) (st : View a) : Prop where
  tree : FinalizedIsAncestor.Represents m a st
  current : st.getCurrentStoreEpoch config = .ok (UInt64.ofNat (now m a))
  stored : st.justifiedCheckpoint.epoch.toNat = justified m a
  realizedEpoch : ∃ state, st.blockStates[root m a (index m a)]? = some state ∧
    state.currentJustifiedCheckpoint.epoch.toNat = realized m a
  pulledEpoch : ∃ cp, st.unrealizedJustifications[root m a (index m a)]? = some cp ∧
    cp.epoch.toNat = pulled m a

def Agrees (m : Memory) (a : Args) (config : Config) (st : View a) : Prop :=
  ∀ payload, match st.isViableLeaf config ⟨root m a (index m a),payload⟩ with
    | .ok yes => ref m a = (Status.OK,some (if yes then 1 else 0))
    | .error (.arith _) => ref m a = (Status.INVALID_OVERFLOW,none)
    | .error (.unknownBlock _) => ref m a = (Status.INVALID_UNKNOWN_BLOCK,none)
    | .error _ => False

def result (m : Memory) (a : Args) (status : Nat) (f : Memory) : Prop :=
  status = (ref m a).1 ∧
    (∀ v, (ref m a).2 = some v → v ≤ 1 ∧ HoldsU64 f a.out v) ∧
    (status ≠ 0 → ∀ x, Writable a x → f x = m x) ∧
    ∀ config st, Represents m a config st → Agrees m a config st

def spec : Spec Args where
  name := "lantern_viable_leaf"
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
  cases eligible m a with
  | none => simp only;decide
  | some j =>
    unfold CheckpointIs.ref
    cases CheckpointBlock.ref m a with
    | error => simp only;decide
    | ok x => cases x with
      | none => simp only;decide
      | some p => simp only;decide

variable {m : Memory} {a : Args} {config : Config} {st : View a}

theorem voting (he : Entry m a) (hs : Represents m a config st) :
    ∃ cp, st.getVotingSource config (root m a (index m a)) = .ok cp ∧ cp.epoch.toNat = source m a := by
  obtain ⟨block,lookup,slot,_⟩ := hs.tree.1 _ he.current
  have atBlock : st.block (root m a (index m a)) = .ok block := by
    rw [Store.block,lookup];rfl
  have blk : (EthLib.Consensus.computeEpochAtSlot (StoreSize.parameters a.preset) block.slot).toNat = blockEpoch m a := by
    have pe : StoreSize.parameters a.preset = ComputeEpochAtSlot.toEthLibPreset a.preset := by cases a.preset <;> rfl
    rw [blockEpoch,ComputeEpochAtSlot.ref,← slot,UInt64.ofNat_toNat,← pe]
  have cond : EthLib.Consensus.computeEpochAtSlot (StoreSize.parameters a.preset) block.slot <
      UInt64.ofNat (now m a) ↔ blockEpoch m a < now m a := by
    rw [UInt64.lt_iff_toNat_lt,blk,UInt64.toNat_ofNat_of_lt' (show now m a < 2^64 from SeenSize.u64At_lt ..)]
  simp only [Store.getVotingSource,atBlock,hs.current,bind,Except.bind,source,cond]
  split
  · obtain ⟨cp,h,t⟩ := hs.pulledEpoch
    rw [h]
    exact ⟨cp,rfl,t⟩
  · obtain ⟨state,h,t⟩ := hs.realizedEpoch
    rw [h]
    exact ⟨_,rfl,t⟩


open EthLib.Consensus (GENESIS_EPOCH ForkChoiceError)
open EthLib.Base.Uint64 (addChecked)

private def justification (current stored vote : UInt64) : Except ForkChoiceError Bool := do
  if stored = GENESIS_EPOCH ∨ vote = stored then pure true
  else
    let bound ← (addChecked vote 2).mapError .arith
    pure (current ≤ bound)

private theorem checked (current stored vote : UInt64) :
    justification current stored vote =
    match check current.toNat stored.toNat vote.toNat with
    | none => .error (.arith .overflow)
    | some j => .ok (decide (j = 1)) := by
  have z : stored = GENESIS_EPOCH ↔ stored.toNat = 0 := by
    rw [← UInt64.toNat_inj];rfl
  have eq : vote = stored ↔ vote.toNat = stored.toNat := UInt64.toNat_inj.symm
  simp only [justification,check,z,eq]
  by_cases g : stored.toNat = 0
  · rw [ite_eq_left (Or.inl g),ite_eq_left g];rfl
  rw [ite_eq_right g]
  by_cases same : vote.toNat = stored.toNat
  · rw [ite_eq_left (Or.inr same),ite_eq_left same];rfl
  rw [ite_eq_right (not_or.mpr ⟨g,same⟩),ite_eq_right same]
  simp only [addChecked,show (2 : UInt64).toNat = 2 from rfl]
  split
  case isFalse => rfl
  case isTrue h =>
    simp only [Except.mapError,bind,Except.bind,pure,Except.pure,UInt64.le_iff_toNat_le,
      UInt64.toNat_add,show (2 : UInt64).toNat = 2 from rfl,Nat.mod_eq_of_lt h]
    split <;> simp_all

theorem checkBit {c s v j : Nat} (h : check c s v = some j) : j = 0 ∨ j = 1 := by
  unfold check at h
  split at h <;> try split at h <;> try split at h <;> try split at h
  all_goals simp_all

theorem agrees (he : Entry m a) (config : Config) (st : View a) (hs : Represents m a config st) :
    Agrees m a config st := by
  obtain ⟨cp,vote,epoch⟩ := voting he hs
  have h := FinalizedIsAncestor.agrees ⟨he.toEntry,he.finalized⟩ st hs.tree
  have justificationEq := checked (UInt64.ofNat (now m a)) st.justifiedCheckpoint.epoch cp.epoch
  rw [UInt64.toNat_ofNat_of_lt' (show now m a < 2^64 from SeenSize.u64At_lt ..),hs.stored,epoch] at justificationEq
  intro payload
  have factor : st.isViableLeaf config ⟨root m a (index m a),payload⟩ = (do
      let j ← justification (UInt64.ofNat (now m a)) st.justifiedCheckpoint.epoch cp.epoch
      let r ← st.getCheckpointBlock (root m a (index m a)) st.finalizedCheckpoint.epoch
      return j && (decide (st.finalizedCheckpoint.epoch = GENESIS_EPOCH) ||
        decide (st.finalizedCheckpoint.root = r))) := by
    simp only [Store.isViableLeaf,hs.current,vote,justification,bind,Except.bind]
    split
    · rfl
    · cases (addChecked cp.epoch 2).mapError ForkChoiceError.arith <;> rfl
  rw [factor,justificationEq]
  unfold ref eligible
  cases choice : check (now m a) (justified m a) (source m a) with
  | none => rfl
  | some j =>
    have bit := checkBit choice
    have zero : st.finalizedCheckpoint.epoch = GENESIS_EPOCH ↔ target m a = 0 := by
      rw [hs.tree.2,← he.finalized,← UInt64.toNat_inj]
      change (UInt64.ofNat (target m a)).toNat = 0 ↔ _
      rw [UInt64.toNat_ofNat_of_lt' (show target m a < 2^64 from SeenSize.u64At_lt ..)]
    unfold FinalizedIsAncestor.Agrees at h
    dsimp only at h
    cases path : st.getCheckpointBlock (root m a (index m a)) st.finalizedCheckpoint.epoch with
    | error err =>
      rw [path] at h
      cases err with
      | arith _ | unknownBlock _ => rw [h];rfl
      | _ => exact False.elim h
    | ok r =>
      rw [path] at h
      rw [h]
      simp only [bind,Except.bind,pure,Except.pure,Option.map,combine,zero]
      by_cases gen : target m a = 0 <;> by_cases same : st.finalizedCheckpoint.root = r <;>
        rcases bit with rfl|rfl <;> simp [gen,same,show r = st.finalizedCheckpoint.root ↔ st.finalizedCheckpoint.root = r from eq_comm]

abbrev ControlTrace (machine : Machine Args)
    (executed : machine.Env → machine.Final → List Address → Prop) : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Address), Entry m₁ a → Entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    executed e₁ f₁ pcs₁ → executed e₂ f₂ pcs₂ → pcs₁ = pcs₂

end Lantern.Reference.ViableLeaf
