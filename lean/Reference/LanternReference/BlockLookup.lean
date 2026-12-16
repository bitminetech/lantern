import LanternReference.FindNode
import LanternReference.RootLookup
import LanternReference.ConsensusEquality
import LanternReference.SeenSize

namespace Lantern.Reference.BlockLookup

open Lantern.Models Lantern.Contract

/-- The first pointer is the newest Store block, or the start of the
Seen view if there are no Store blocks. The two counts and physical row
sizes are known by the table owners, independently of the query bytes. -/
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
  if i < a.split then a.table - i*a.stride else a.second + (i-a.split)*a.stride₂

def delta (a : Args) := (-addr a.stride).toNat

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
  strideEq : u64At m (a.query+40) = delta a
  splitEq : u64At m (a.query+48) = a.split
  strideEq₂ : u64At m (a.query+56) = a.stride₂
  leftFits : (a.split-1)*a.stride ≤ a.table
  splitLe : a.split ≤ a.count
  first : a.split = 0 → a.table = a.second
  strideAligned : a.stride % 8 = 0
  strideAligned₂ : a.stride₂ % 8 = 0
  room : 0 < a.split → 32 ≤ a.stride
  room₂ : a.split < a.count → 32 ≤ a.stride₂

def missing : Nat := 2^64 - 1

/-- The first row whose leading ETHLIB Root is the requested 32-byte key.
Indices below split select Store nodes in descending insertion order.
The rest select Seen blocks in ascending insertion order. Only root
bytes decide the selection, leaving metadata in the owner's rows. -/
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

theorem nextLeft {m : Memory} {a : Args} (he : Entry m a) (i : Nat) (lt : i+1 < a.split) :
    addr (atIndex a i) + addr (delta a) = addr (atIndex a (i+1)) := by
  have step : addr (delta a) = -addr a.stride := BitVec.ofNat_toNat 64 (-addr a.stride)
  have room := Nat.le_trans (Nat.mul_le_mul_right a.stride (by omega : i+1 ≤ a.split-1)) he.leftFits
  rw [Nat.succ_mul] at room
  have eq : atIndex a i = atIndex a (i+1) + a.stride := by
    simp only [atIndex,ite_eq_left lt,ite_eq_left (by omega : i < a.split),Nat.succ_mul]
    omega
  rw [step,eq,show ∀ p q, addr (p+q) = addr p + addr q from fun _ _ => BitVec.ofNat_add ..]
  simp [BitVec.add_assoc]
  bv_omega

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
  split
  · have := h.tableAligned
    have : (i*a.stride)%8 = 0 := by simp [Nat.mul_mod,h.strideAligned]
    omega
  · simp [Nat.add_mod,Nat.mul_mod,h.secondAligned,h.strideAligned₂]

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

/-- Which row supplies the payload status and slot. The Store index is
in insertion order, matching the node number used by fork choice. -/
inductive Row where
  | node (index : Nat)
  | seen (index : Nat)
  | absent
  deriving DecidableEq, Repr

def decode (a : Args) (rank : Nat) : Row :=
  if rank = missing then .absent
  else if rank < a.split then .node (a.split-1-rank)
  else .seen (rank-a.split)

def storeView (a : Args) : FindNode.Args :=
  ⟨a.preset, a.table - (a.split-1)*a.stride, a.query, a.out, a.split, a.stride⟩

def seenView (a : Args) : RootLookup.Args :=
  ⟨a.preset, a.second, a.query, a.out, a.count-a.split, a.stride₂⟩

def fromSeen (index : Nat) : Row :=
  if index = RootLookup.missing then .absent else .seen index

def choose (a : Args) (index : Nat) (fallback : Row) : Row :=
  if index = FindNode.missing then fallback else .node (a.split-1-index)

private theorem seenRows {m : Memory} {a : Args} (he : Entry m a) (i n : Nat)
    (total : a.split+i+n = a.count) :
    decode a (search m a (a.split+i) n) =
      fromSeen (RootLookup.search m (seenView a) i n) := by
  induction n generalizing i with
  | zero =>
    rw [empty,RootLookup.empty]
    simp [decode,fromSeen]
  | succ n ih =>
    have loc : atIndex a (a.split+i) = RootLookup.atIndex (seenView a) i := by
      simp [atIndex,RootLookup.atIndex,seenView,show ¬a.split+i < a.split from by omega]
    have same : hit m a (a.split+i) ↔ RootLookup.hit m (seenView a) i := by
      unfold hit RootLookup.hit
      rw [loc]
      rfl
    rw [more,RootLookup.more]
    by_cases h : hit m a (a.split+i)
    · rw [ite_eq_left h,ite_eq_left (same.mp h)]
      have := countBound he
      have h₁ : a.split+i ≠ missing := by unfold missing; omega
      have h₂ : i ≠ RootLookup.missing := by unfold RootLookup.missing; omega
      simp [decode,fromSeen,h₁,h₂,show ¬a.split+i < a.split from by omega]
    · rw [ite_eq_right h,ite_eq_right (mt same.mpr h),Nat.add_assoc]
      exact ih (i+1) (by omega)

private theorem storeRows {m : Memory} {a : Args} (he : Entry m a) (i n : Nat)
    (total : i+n = a.split) :
    decode a (search m a i (a.count-a.split+n)) =
      choose a (FindNode.search m (storeView a) i n) (fromSeen (RootLookup.ref m (seenView a))) := by
  induction n generalizing i with
  | zero =>
    simp only [Nat.add_zero] at total
    subst i
    rw [Nat.add_zero,FindNode.empty]
    simp only [choose,ite_true]
    exact seenRows he 0 (a.count-a.split) (by have := he.splitLe; omega)
  | succ n ih =>
    have lt : i < a.split := by omega
    have loc : atIndex a i = FindNode.atIndex (storeView a) i := by
      have room := he.leftFits
      have eq := Nat.add_mul (a.split-1-i) i a.stride
      rw [show a.split-1-i+i = a.split-1 from by omega] at eq
      simp only [atIndex,FindNode.atIndex,FindNode.pos,storeView,lt,ite_true,true_or]
      omega
    have same : hit m a i ↔ FindNode.hit m (storeView a) i := by
      unfold hit FindNode.hit
      rw [loc]
      rfl
    rw [← Nat.add_assoc,more,FindNode.more]
    by_cases h : hit m a i
    · rw [ite_eq_left h,ite_eq_left (same.mp h)]
      have hc := countBound he
      have hs := he.splitLe
      have h₁ : i ≠ missing := by unfold missing; omega
      have h₂ : i ≠ FindNode.missing := h₁
      simp [decode,choose,h₁,h₂,lt]
    · rw [ite_eq_right h,ite_eq_right (mt same.mpr h)]
      exact ih (i+1) (by omega)

/-- Decoding the combined rank recovers the same row as the separate
newest-first Store lookup followed, only on a miss, by the Seen lookup. -/
theorem agreement {m : Memory} {a : Args} (he : Entry m a) :
    decode a (ref m a) =
      choose a (FindNode.ref m (storeView a)) (fromSeen (RootLookup.ref m (seenView a))) := by
  have h := storeRows he 0 a.split (by omega)
  rw [Nat.sub_add_cancel he.splitLe] at h
  exact h

def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧ HoldsU64 m' a.out (ref m a)

def spec : Spec Args where
  name := "lantern_block_lookup"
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

end Lantern.Reference.BlockLookup
