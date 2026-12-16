import LanternReference.ConsensusEquality
import LanternReference.SeenSize

namespace Lantern.Reference.SeenKnown

open Lantern.Models Lantern.Contract

-- Views are selected by the owner. For a payload they cover the block
-- hash and parent hash fields of the same store. Otherwise they cover
-- the roots in the store and the roots in the Seen block cache.
structure Args where
  preset : Preset
  table : Nat
  query : Nat
  second : Nat
  out : Nat
  count : Nat
  stride : Nat
  split : Nat
  stride₂ : Nat
  deriving DecidableEq, Repr

def atIndex (a : Args) (i : Nat) :=
  if i < a.split then a.table + i*a.stride else a.second + (i-a.split)*a.stride₂

def argsList (a : Args) := [a.table,a.query,a.second,a.out]

def Readable (a : Args) (p : Address) :=
  (∃ i, i < a.count ∧ Within (atIndex a i) 32 p) ∨ Within a.query 64 p

structure Entry (m : Memory) (a : Args) : Prop where
  tableAligned : a.table % 8 = 0
  secondAligned : a.second % 8 = 0
  tableFit : ∀ i : Fin a.count, Fits (atIndex a i.val) 32
  queryAligned : a.query % 8 = 0
  queryFit : Fits a.query 64
  outAligned : a.out % 8 = 0
  outFits : Fits a.out 8
  apartTable : ∀ i : Fin a.count, Apart a.out 8 (atIndex a i.val) 32
  apartQuery : Apart a.out 8 a.query 64
  countEq : u64At m (a.query+32) = a.count
  strideEq : u64At m (a.query+40) = a.stride
  splitEq : u64At m (a.query+48) = a.split
  strideEq₂ : u64At m (a.query+56) = a.stride₂
  splitLe : a.split ≤ a.count
  first : a.split = 0 → a.table = a.second
  strideAligned : a.stride % 8 = 0
  strideAligned₂ : a.stride₂ % 8 = 0
  room : 0 < a.split → 32 ≤ a.stride
  room₂ : a.split < a.count → 32 ≤ a.stride₂

def missing : Nat := 2^64 - 1

/-- The first row whose leading ETHLIB Root is the requested 32-byte key.
The remaining bytes of each row are independent of the lookup. -/
def lookup (m : Memory) (a : Args) (first n : Nat) : Nat :=
  ((List.range' first n).find? (fun j =>
    decide (ConsensusEquality.root m (atIndex a j) = ConsensusEquality.root m a.query))).getD missing

def ref (m : Memory) (a : Args) : Nat := lookup m a 0 a.count

def hit (m : Memory) (a : Args) (i : Nat) : Prop :=
  u64At m (atIndex a i) = u64At m a.query ∧
  u64At m (atIndex a i+8) = u64At m (a.query+8) ∧
  u64At m (atIndex a i+16) = u64At m (a.query+16) ∧
  u64At m (atIndex a i+24) = u64At m (a.query+24)

instance (m : Memory) (a : Args) (i : Nat) : Decidable (hit m a i) := by
  unfold hit
  infer_instance

theorem key_eq (m : Memory) (a : Args) (i : Nat) :
    ConsensusEquality.root m (atIndex a i) = ConsensusEquality.root m a.query ↔ hit m a i := by
  rw [ConsensusEquality.root_eq]
  simp [ConsensusEquality.words,hit,Nat.add_assoc]

abbrev search := lookup

theorem empty (m : Memory) (a : Args) (i : Nat) : search m a i 0 = missing := rfl

theorem more (m : Memory) (a : Args) (i n : Nat) :
    search m a i (n+1) = if hit m a i then i else search m a (i+1) n := by
  by_cases h : hit m a i <;> simp [search,lookup,List.range'_succ,key_eq,h]

theorem ref_eq (m : Memory) (a : Args) : ref m a = search m a 0 a.count := rfl

theorem countBound {m : Memory} {a : Args} (h : Entry m a) : a.count < 2^64 :=
  h.countEq ▸ SeenSize.u64At_lt m (a.query+32)

theorem searchBound {m : Memory} {a : Args} (h : Entry m a) (i n : Nat)
    (total : i+n = a.count) : search m a i n < 2^64 := by
  induction n generalizing i with
  | zero => rw [empty]; decide
  | succ k ih =>
    rw [more]
    split
    · have := countBound h; omega
    · exact ih (i+1) (by omega)

theorem fitAt {m : Memory} {a : Args} (h : Entry m a) {i : Nat} (lt : i < a.count) :
    Fits (atIndex a i) 32 := h.tableFit ⟨i,lt⟩

theorem firstIndex {m : Memory} {a : Args} (h : Entry m a) :
    atIndex a 0 = a.table := by
  by_cases z : a.split = 0
  · simp [atIndex,z,h.first z]
  · simp [atIndex,Nat.pos_of_ne_zero z]

theorem nextLeft (a : Args) (i : Nat) (lt : i+1 < a.split) :
    atIndex a i + a.stride = atIndex a (i+1) := by
  simp only [atIndex,ite_eq_left lt,ite_eq_left (by omega : i < a.split),Nat.succ_mul,Nat.add_assoc]

theorem nextStart (a : Args) (i : Nat) (eq : i+1 = a.split) :
    atIndex a (i+1) = a.second := by
  simp [atIndex,eq]

theorem nextRight (a : Args) (i : Nat) (gt : a.split < i+1) :
    atIndex a i + a.stride₂ = atIndex a (i+1) := by
  simp only [atIndex,ite_eq_right (by omega : ¬i < a.split),ite_eq_right (by omega : ¬i+1 < a.split),
    show i+1-a.split = (i-a.split)+1 from by omega,Nat.succ_mul,Nat.add_assoc]

theorem alignedAt {m : Memory} {a : Args} (h : Entry m a) (i : Nat) :
    atIndex a i % 8 = 0 := by
  unfold atIndex
  split <;> simp [Nat.add_mod,Nat.mul_mod,h.tableAligned,h.secondAligned,h.strideAligned,h.strideAligned₂]

theorem word (m : Memory) (p : Nat) : (addr (u64At m p)).toNat = u64At m p :=
  Nat.mod_eq_of_lt (SeenSize.u64At_lt m p)

def mismatch (m : Memory) (a : Args) (i : Nat) : BitVec 64 :=
  (addr (u64At m (atIndex a i)) ^^^ addr (u64At m a.query)) |||
  (addr (u64At m (atIndex a i+8)) ^^^ addr (u64At m (a.query+8))) |||
  (addr (u64At m (atIndex a i+16)) ^^^ addr (u64At m (a.query+16))) |||
  (addr (u64At m (atIndex a i+24)) ^^^ addr (u64At m (a.query+24)))

theorem hit_iff (m : Memory) (a : Args) (i : Nat) :
    mismatch m a i = 0#64 ↔ hit m a i := by
  simp only [mismatch,BitVec.or_eq_zero_iff,BitVec.xor_eq_zero_iff,and_assoc]
  simp only [← BitVec.toNat_inj,word,hit]

def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧ HoldsU64 m' a.out (ref m a)

def spec : Spec Args where
  name := "lantern_seen_known"
  entry := Entry
  readable := fun _ a x => Readable a x
  writable := fun _ a x => Within a.out 8 x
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
  intro m a status m' _ _ h
  have hz : status = Status.OK := h.1
  rw [hz]
  decide

abbrev ControlTrace (machine : Machine Args)
    (executed : machine.Env → machine.Final → List Address → Prop) : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Address), Entry m₁ a → Entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    executed e₁ f₁ pcs₁ → executed e₂ f₂ pcs₂ → pcs₁ = pcs₂

end Lantern.Reference.SeenKnown
