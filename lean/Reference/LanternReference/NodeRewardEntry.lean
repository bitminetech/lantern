import LanternReference.ConsensusEquality
import LanternReference.PubkeyCacheSize
import LanternReference.GetMaxPayloadGasLimit

namespace Lantern.Reference.NodeRewardEntry

open Lantern.Models Lantern.Contract

/-- The pre-state owner establishes the balance extent independently.
The staged rows occupy a fixed array shared by the proposer and committee. -/
structure Args where
  preset : Preset
  table : Nat
  query : Nat
  balances : Nat
  out : Nat
  count : Nat
  length : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.table,a.query,a.balances,a.out]

def extent (a : Args) := (PubkeyCacheSize.syncCommitteeSize a.preset + 2)*24

def Readable (a : Args) (p : Address) :=
  Within a.table (extent a) p ∨ Within a.query 24 p ∨ Within a.balances (a.length*8) p

def Writable (a : Args) (p : Address) := Within a.table (extent a) p ∨ Within a.out 16 p

structure Entry (m : Memory) (a : Args) : Prop where
  tableAligned : a.table % 8 = 0
  tableFit : Fits a.table (extent a)
  queryAligned : a.query % 8 = 0
  queryFit : Fits a.query 24
  balancesAligned : a.balances % 8 = 0
  balancesFit : Fits a.balances (a.length*8)
  outAligned : a.out % 8 = 0
  outFits : Fits a.out 16
  apartTable : Apart a.out 16 a.table (extent a)
  apartQuery : Apart a.out 16 a.query 24
  apartBalances : Apart a.out 16 a.balances (a.length*8)
  tableQuery : Apart a.table (extent a) a.query 24
  tableBalances : Apart a.table (extent a) a.balances (a.length*8)
  countEq : u64At m (a.query+16) = a.count
  lengthEq : u64At m (a.query+8) = a.length
  room : a.count ≤ PubkeyCacheSize.syncCommitteeSize a.preset + 1

def atIndex (a : Args) (i : Nat) := a.table + i*24
def slot (a : Args) := atIndex a a.count
def key (m : Memory) (p : Nat) : EthLib.Consensus.ValidatorIndex := ConsensusEquality.scalar m p
def wanted (m : Memory) (a : Args) := (key m a.query).toNat
def balanceAt (m : Memory) (a : Args) := a.balances + wanted m a * 8
def balance (m : Memory) (a : Args) : EthLib.Consensus.Gwei :=
  ConsensusEquality.scalar m (balanceAt m a)

/-- Select the first staged record in committee traversal order.
The next free ordinal signals a miss, even for an empty prefix. -/
def search (m : Memory) (a : Args) (first n : Nat) : Nat :=
  ((List.range' first n).find? (fun j =>
    decide (key m (atIndex a j) = key m a.query))).getD a.count

def ref (m : Memory) (a : Args) := search m a 0 a.count

def hit (m : Memory) (a : Args) (i : Nat) : Prop :=
  u64At m (atIndex a i) = u64At m a.query

instance (m : Memory) (a : Args) (i : Nat) : Decidable (hit m a i) := by unfold hit; infer_instance

theorem empty (m : Memory) (a : Args) (i : Nat) : search m a i 0 = a.count := rfl

theorem more (m : Memory) (a : Args) (i n : Nat) :
    search m a i (n+1) = if hit m a i then i else search m a (i+1) n := by
  by_cases h : hit m a i <;> unfold hit at * <;> simp [search,List.range'_succ,key,ConsensusEquality.scalar_eq,h]

theorem ref_eq (m : Memory) (a : Args) : ref m a = search m a 0 a.count := rfl

theorem scalar (m : Memory) (p : Nat) : (ConsensusEquality.scalar m p).toNat = u64At m p := by
  rw [ConsensusEquality.scalar,SeenSize.ethRead_eq]
  exact UInt64.toNat_ofNat_of_lt' (SeenSize.u64At_lt m p)

theorem wantedEq (m : Memory) (a : Args) : wanted m a = u64At m a.query := scalar _ _

theorem balanceEq (m : Memory) (a : Args) : (balance m a).toNat = u64At m (balanceAt m a) :=
  scalar _ _

theorem fitAt {m : Memory} {a : Args} (h : Entry m a) {i : Nat} (le : i ≤ a.count) :
    i*24 + 24 ≤ extent a := by
  have := h.room
  unfold extent
  omega

theorem countBound {m : Memory} {a : Args} (h : Entry m a) : a.count+1 < 2^64 := by
  have := fitAt h (Nat.le_refl _)
  have ht := h.tableFit
  unfold Fits at ht
  omega

theorem nextIndex (a : Args) (i : Nat) :
    atIndex a i + 24 = atIndex a (i+1) := by
  simp only [atIndex,Nat.succ_mul,Nat.add_assoc]

theorem alignedAt {m : Memory} {a : Args} (h : Entry m a) (i : Nat) :
    atIndex a i % 8 = 0 := by
  simp [atIndex,Nat.add_mod,Nat.mul_mod,h.tableAligned]

theorem word (m : Memory) (p : Nat) : (addr (u64At m p)).toNat = u64At m p :=
  Nat.mod_eq_of_lt (SeenSize.u64At_lt m p)

def valid (m : Memory) (a : Args) := wanted m a < a.length
instance (m : Memory) (a : Args) : Decidable (valid m a) := by unfold valid; infer_instance

def invalid : Nat := 56

def Post (m : Memory) (a : Args) (i status : Nat) (f : Memory) : Prop :=
  if i = a.count ∧ ¬valid m a then status = invalid ∧ f = m
  else status = Status.OK ∧ HoldsU64 f a.out i ∧
    HoldsU64 f (a.out+8) (if i = a.count then a.count+1 else a.count) ∧
    (i = a.count → HoldsU64 f (slot a) (wanted m a) ∧
      HoldsU64 f (slot a+8) (balance m a).toNat ∧ HoldsU64 f (slot a+16) 0) ∧
    ∀ q, ¬Within a.out 16 q → (i ≠ a.count ∨ ¬Within (slot a) 24 q) → f q = m q

def result (m : Memory) (a : Args) (status : Nat) (f : Memory) : Prop :=
  Post m a (ref m a) status f

def spec : Spec Args where
  name := "lantern_node_reward_entry"
  entry := Entry
  readable := fun _ a x => Readable a x
  writable := fun _ a x => Writable a x
  state := fun _ a x => Within a.table (extent a) x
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
  change Post m a (ref m a) status f at h
  unfold Post at h
  split at h <;> rw [h.1] <;> decide

variable {m f g : Memory} {a : Args} {i status p v : Nat}

theorem Post.rollback (h : Post m a i status f) (bad : status ≠ 0) : f = m := by
  unfold Post at h
  split at h
  · exact h.2
  · exact (bad h.1).elim

theorem Post.frame (h : Post m a i status f) (he : Entry m a) (q : Address)
    (no : ¬Writable a q) : f q = m q := by
  unfold Post at h
  split at h
  · rw [h.2]
  apply h.2.2.2.2 q (fun ho => no (.inr ho))
  right
  have ht := fitAt he (Nat.le_refl _)
  intro hq
  apply no
  left
  unfold Within slot atIndex at *
  omega

structure Write (m : Memory) (p v : Nat) (f : Memory) : Prop where
  holds : HoldsU64 f p v
  frame : ∀ q, ¬Within p 8 q → f q = m q

theorem Write.keep (w : Write m p v f) {t x : Nat} (old : HoldsU64 m t x)
    (ht : Fits t 8) (apart : Apart t 8 p 8) : HoldsU64 f t x := by
  refine ⟨old.1,Eq.trans (GetMaxPayloadGasLimit.u64At_congr ?_) old.2⟩
  intro j hj
  apply w.frame
  unfold Fits Within Apart at *
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

theorem postHit (he : Entry m a) (lt : i < a.count) (w : Write m a.out i f)
    (v : Write f (a.out+8) a.count g) : Post m a i Status.OK g := by
  have := he.outFits
  unfold Fits at this
  have ne := Nat.ne_of_lt lt
  rw [Post,ite_eq_right (fun h => ne h.1),ite_eq_right ne]
  refine ⟨rfl,v.keep w.holds (by unfold Fits; omega) (by unfold Apart;omega),v.holds,
    fun h => (ne h).elim,?_⟩
  intro q no _
  unfold Within at no
  exact (v.frame q (by unfold Within;omega)).trans (w.frame q (by unfold Within;omega))

theorem postAppend (he : Entry m a) (ok : valid m a) {b c d : Memory}
    (w : Write m (slot a) (wanted m a) b)
    (x : Write b (slot a+8) (balance m a).toNat c) (y : Write c (slot a+16) 0 d)
    (z : Write d a.out a.count f) (v : Write f (a.out+8) (a.count+1) g) :
    Post m a a.count Status.OK g := by
  have ht := he.tableFit
  have ho := he.outFits
  have ha := he.apartTable
  have hs : slot a + 24 ≤ a.table + extent a := by
    have := fitAt he (Nat.le_refl _)
    unfold slot atIndex
    omega
  have hl : a.table ≤ slot a := Nat.le_add_right _ _
  unfold Fits at ht ho
  unfold Apart at ha
  rw [Post,ite_eq_right (fun h => h.2 ok),ite_eq_left rfl]
  refine ⟨rfl,v.keep z.holds (by unfold Fits;omega) (by unfold Apart;omega),v.holds,?_,?_⟩
  · intro _
    refine ⟨v.keep (z.keep (y.keep (x.keep w.holds ?_ ?_) ?_ ?_) ?_ ?_) ?_ ?_,
      v.keep (z.keep (y.keep x.holds ?_ ?_) ?_ ?_) ?_ ?_,
      v.keep (z.keep y.holds ?_ ?_) ?_ ?_⟩ <;> simp only [Fits,Apart] <;> omega
  intro q no outside
  have nq := outside.resolve_left (fun h => h rfl)
  unfold Within at no nq
  rw [v.frame q (by unfold Within;omega),z.frame q (by unfold Within;omega),
    y.frame q (by unfold Within;omega),x.frame q (by unfold Within;omega),
    w.frame q (by unfold Within;omega)]

theorem postMiss (m : Memory) (a : Args) (bad : ¬valid m a) :
    Post m a a.count invalid m := by simp [Post,bad]

abbrev ControlTrace (machine : Machine Args)
    (executed : machine.Env → machine.Final → List Address → Prop) : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Address), Entry m₁ a → Entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    executed e₁ f₁ pcs₁ → executed e₂ f₂ pcs₂ → pcs₁ = pcs₂

end Lantern.Reference.NodeRewardEntry
