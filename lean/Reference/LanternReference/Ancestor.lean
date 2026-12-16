import EthLib.Consensus.ForkChoice.Store
import LanternReference.GetMaxPayloadGasLimit
import LanternReference.StoreSize
import LanternReference.SeenSize

namespace Lantern.Reference.Ancestor

open Lantern.Models Lantern.Contract
open EthLib.Consensus (Store ForkChoiceNode PayloadStatus Root)

structure Args where
  preset : Preset
  fork : Fork
  store : Nat
  node : Nat
  slot : Nat
  out : Nat
  extent : Nat
  size : Nat
  deriving DecidableEq, Repr

inductive Shape where
  | mainnet | mainnetG | minimal | minimalG
  deriving DecidableEq, Repr

def Args.shape (a : Args) : Shape :=
  match a.preset, a.fork with
  | .mainnet, .gloas => .mainnetG
  | .mainnet, _ => .mainnet
  | .minimal, .gloas => .minimalG
  | .minimal, _ => .minimal

def Shape.bytes : Shape → Nat
  | .mainnet | .mainnetG => 576
  | .minimal | .minimalG => 328

def Shape.gloas : Shape → Bool
  | .mainnetG | .minimalG => true
  | _ => false

def argsList (a : Args) := [a.store, a.node, a.slot, a.out]
abbrev stride := StoreSize.nodeStride
abbrev start : Nat := 2224
def missing : Nat := 2^64-1
def index (m : Memory) (a : Args) := u64At m a.node
def payload (m : Memory) (a : Args) := u64At m (a.node+8)
def target (m : Memory) (a : Args) := u64At m a.slot
def offset (a : Args) (i : Nat) := start + i * stride a.preset
def row (a : Args) (i : Nat) := a.store + offset a i
def height (m : Memory) (a : Args) (i : Nat) := u64At m (row a i + 64)
def parent (m : Memory) (a : Args) (i : Nat) := u64At m (row a i + 80)
def inherited (m : Memory) (a : Args) (i : Nat) :=
  if a.fork = .gloas then u64At m (row a i + 256) else 2

theorem shapeBytes (a : Args) : a.shape.bytes = stride a.preset := by
  cases a with
  | mk p f st n sl o ex sz => cases p <;> cases f <;> simp [Args.shape,Shape.bytes,stride]

theorem shapeFork (a : Args) : a.shape.gloas = true ↔ a.fork = .gloas := by
  cases a with
  | mk p f st n sl o ex sz => cases p <;> cases f <;> simp [Args.shape,Shape.gloas]

def Readable (a : Args) (q : Address) :=
  Within a.store a.extent q ∨ Within a.node 16 q ∨ Within a.slot 8 q

/-- A borrowed Store projection. The caller supplies the accessible extent and
the number of live entries. The parent order bounds traversal independently of slots. -/
structure Entry (m : Memory) (a : Args) : Prop where
  storeFit : Fits a.store a.extent
  storeAligned : a.store % 8 = 0
  nodeFit : Fits a.node 16
  nodeAligned : a.node % 8 = 0
  slotFit : Fits a.slot 8
  slotAligned : a.slot % 8 = 0
  outFits : Fits a.out 16
  outAligned : a.out % 8 = 0
  apartStore : Apart a.out 16 a.store a.extent
  apartNode : Apart a.out 16 a.node 16
  apartSlot : Apart a.out 16 a.slot 8
  extent : u64At m a.store = a.extent
  blocks : u64At m (a.store+264) = start
  count : u64At m (a.store+272) = a.size
  room : offset a a.size ≤ a.extent
  current : index m a < a.size
  valid : payload m a ≤ 2
  pending : a.fork ≠ .gloas → payload m a = 2
  order : ∀ i, i < a.size → parent m a i = missing ∨ parent m a i < i
  status : ∀ i, i < a.size → parent m a i ≠ missing → inherited m a i ≤ 2

abbrev Answer := Option (Nat × Nat)
def walk (m : Memory) (a : Args) : Nat → Nat → Nat → Answer
  | 0, _, _ => none
  | fuel+1, i, p =>
    if height m a i ≤ target m a then some (i,p)
    else if parent m a i = missing then none
    else walk m a fuel (parent m a i) (inherited m a i)

def ref (m : Memory) (a : Args) := walk m a a.size (index m a) (payload m a)
def code : Answer → Nat
  | some _ => Status.OK
  | none => Status.INVALID_UNKNOWN_BLOCK

def root (m : Memory) (a : Args) (i : Nat) : Root :=
  Vector.ofFn fun j => byteAt m (row a i + j.val)

def asStatus (p : Nat) : PayloadStatus :=
  if p = 0 then .empty else if p = 1 then .full else .pending

def asNode (m : Memory) (a : Args) (i p : Nat) : ForkChoiceNode :=
  ⟨root m a i,asStatus p⟩

abbrev View (a : Args) := Store (StoreSize.parameters a.preset) (forkToEthLib a.fork)

/-- Byte-level handles denote block roots in the ETHLIB store. A cached edge
records the status computed from the bids of the child and the parent.
This relation mentions neither an ancestor nor a traversal result. -/
def Represents (m : Memory) (a : Args) (st : View a) : Prop :=
  ∀ i, i < a.size → ∃ block, st.blocks[root m a i]? = some block ∧
    block.slot.toNat = height m a i ∧
    (parent m a i = missing → st.blocks[block.parentRoot]? = none) ∧
    (parent m a i ≠ missing →
      block.parentRoot = root m a (parent m a i) ∧
      ∃ prev, st.blocks[block.parentRoot]? = some prev ∧ prev.slot < block.slot ∧
        Store.parentPayloadStatus block prev = asStatus (inherited m a i))

def Agrees (m : Memory) (a : Args) (st : View a) (i p : Nat) (answer : Answer) : Prop :=
  let actual := st.getAncestor (asNode m a i p) (UInt64.ofNat (target m a))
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
theorem correspondsOrdered {m : Memory} {a : Args}
    (order : ∀ i, i < a.size → parent m a i = missing ∨ parent m a i < i) (st : View a) (hs : Represents m a st)
    (fuel i p : Nat) (live : i < a.size) (enough : i < fuel) :
    Agrees m a st i p (walk m a fuel i p) := by
  induction fuel generalizing i p with
  | zero => omega
  | succ fuel ih =>
    have rowData := hs i live
    let block := Classical.choose rowData
    have lookup := (Classical.choose_spec rowData).1
    have slot := (Classical.choose_spec rowData).2.1
    have lost := (Classical.choose_spec rowData).2.2.1
    have edge := (Classical.choose_spec rowData).2.2.2
    have ht : (UInt64.ofNat (target m a)).toNat = target m a :=
      Nat.mod_eq_of_lt (SeenSize.u64At_lt ..)
    unfold Agrees
    dsimp only
    rw [walk,step (a := a) st (asNode m a i p) (UInt64.ofNat (target m a)) block lookup]
    simp only [block,asNode,UInt64.le_iff_toNat_le,slot,ht]
    by_cases stop : height m a i ≤ target m a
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


theorem corresponds {m : Memory} {a : Args} (he : Entry m a) (st : View a) (hs : Represents m a st)
    (fuel i p : Nat) (live : i < a.size) (enough : i < fuel) :
    Agrees m a st i p (walk m a fuel i p) :=
  correspondsOrdered he.order st hs fuel i p live enough

theorem bounds {m : Memory} {a : Args} (he : Entry m a) {i : Nat} (hi : i < a.size) :
    offset a i + 264 ≤ a.extent := by
  have h := Nat.mul_le_mul_right (stride a.preset) hi
  rw [Nat.succ_mul] at h
  have lo : 264 ≤ stride a.preset := by cases a.preset <;> decide
  have cap := he.room
  unfold offset start at cap ⊢
  omega

theorem aligned (a : Args) (i : Nat) : offset a i % 8 = 0 := by
  unfold offset start
  cases a.preset <;> simp only [stride,StoreSize.stride_mainnet,StoreSize.stride_minimal] <;> omega

theorem sizeBound {m : Memory} {a : Args} (he : Entry m a) : a.size < 2^64 := by
  have lo : 1 ≤ stride a.preset := by cases a.preset <;> decide
  have h := Nat.mul_le_mul_left a.size lo
  have cap := he.room
  have fit := he.storeFit
  unfold Fits at fit
  unfold offset start at cap
  omega

theorem validAnswer {m : Memory} {a : Args} (he : Entry m a)
    (fuel i p : Nat) (live : i < a.size) (valid : p ≤ 2) {j q : Nat}
    (h : walk m a fuel i p = some (j,q)) : j < a.size ∧ q ≤ 2 := by
  induction fuel generalizing i p with
  | zero => cases h
  | succ fuel ih =>
    rw [walk] at h
    split at h
    · cases h; exact ⟨live,valid⟩
    split at h
    · cases h
    next edge =>
      exact ih _ _ (Nat.lt_trans ((he.order i live).resolve_left edge) live) (he.status i live edge) h

def result (m : Memory) (a : Args) (status : Nat) (f : Memory) : Prop :=
  status = code (ref m a) ∧
    (∀ j q, ref m a = some (j,q) → j < a.size ∧ q ≤ 2 ∧
      HoldsU64 f a.out j ∧ HoldsU64 f (a.out+8) q) ∧
    (ref m a = none → f = m) ∧
    ∀ st : View a, Represents m a st → Agrees m a st (index m a) (payload m a) (ref m a)

structure Write (m : Memory) (p v : Nat) (f : Memory) : Prop where
  holds : HoldsU64 f p v
  frame : ∀ q, ¬Within p 8 q → f q = m q

def Writable (a : Args) (p : Address) := Within a.out 16 p

def Post (m : Memory) (a : Args) (status : Nat) (f : Memory) :=
  result m a status f ∧ ∀ q, ¬Writable a q → f q = m q

theorem postMiss {m : Memory} {a : Args} (he : Entry m a) (h : ref m a = none) :
    Post m a 33 m := by
  refine ⟨⟨by rw [h];rfl,?_,fun _ => rfl,fun st hs => corresponds he st hs _ _ _ he.current he.current⟩,fun _ _ => rfl⟩
  intro j q eq
  rw [h] at eq
  contradiction

theorem postHit {m g f : Memory} {a : Args} {i p : Nat} (he : Entry m a)
    (h : ref m a = some (i,p)) (w : Write m a.out i g) (v : Write g (a.out+8) p f) :
    Post m a 0 f := by
  refine ⟨⟨by rw [h];rfl,?_,by rw [h]; simp,fun st hs => corresponds he st hs _ _ _ he.current he.current⟩,?_⟩
  · intro j q eq
    rw [h] at eq
    cases eq
    have ok := validAnswer he a.size _ _ he.current he.valid h
    refine ⟨ok.1,ok.2,?_,v.holds⟩
    refine ⟨w.holds.1,Eq.trans (GetMaxPayloadGasLimit.u64At_congr ?_) w.holds.2⟩
    intro k hk
    apply v.frame
    have fit := he.outFits
    unfold Fits at fit
    unfold Within
    simp only [addr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : a.out+k < 2^64)]
    omega
  · intro q hq
    unfold Writable Within at hq
    exact (v.frame _ (by unfold Within;omega)).trans (w.frame _ (by unfold Within;omega))

def spec : Spec Args where
  name := "lantern_ancestor"
  entry := Entry
  readable := fun _ a x => Readable a x
  writable := fun _ a x => Within a.out 16 x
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
  have eq : s = code (ref m a) := h.1
  rw [eq]
  cases ref m a <;> simp [code,Status.OK,Status.INVALID_UNKNOWN_BLOCK,Status.BUFFER_TOO_SMALL]

abbrev ControlTrace (machine : Machine Args)
    (executed : machine.Env → machine.Final → List Address → Prop) : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Address), Entry m₁ a → Entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    executed e₁ f₁ pcs₁ → executed e₂ f₂ pcs₂ → pcs₁ = pcs₂

end Lantern.Reference.Ancestor
