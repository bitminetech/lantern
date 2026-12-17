import LanternReference.ConsensusEquality
import LanternReference.SeenSize

namespace Lantern.Reference.NodeChildren

open Lantern.Models Lantern.Contract

/-- Count and stride describe the independent extent supplied by the owner
of the table. Their wire copies in the query are checked by the caller. -/
structure Args where
  preset : Preset
  table : Nat
  query : Nat
  out : Nat
  count : Nat
  stride : Nat
  deriving DecidableEq, Repr

/-- The view begins at parent_root and ends after the last status. -/
def span (a : Args) := if a.count = 0 then 0 else (a.count-1)*a.stride + 64

def argsList (a : Args) := [a.table,a.query,a.out]

def Readable (a : Args) (p : Address) :=
  Within a.table (span a) p ∨ Within a.query 56 p

structure Entry (m : Memory) (a : Args) : Prop where
  tableAligned : a.table % 8 = 0
  tableFit : Fits a.table (span a)
  queryAligned : a.query % 8 = 0
  queryFit : Fits a.query 56
  outAligned : a.out % 8 = 0
  outFits : Fits a.out 8
  apartTable : Apart a.out 8 a.table (span a)
  apartQuery : Apart a.out 8 a.query 56
  countEq : u64At m (a.query+32) = a.count
  strideEq : u64At m (a.query+40) = a.stride
  strideAligned : a.stride % 8 = 0
  room : 0 < a.count → 64 ≤ a.stride

def missing : Nat := 2^64 - 1

def atIndex (a : Args) (i : Nat) := a.table + i*a.stride

/-- Find the first child with the given parent Root and requested status.
Import scheduling requests NODE_BLOCK_WAITING, whose wire value is 1. -/
def lookup (m : Memory) (a : Args) (first n : Nat) : Nat :=
  ((List.range' first n).find? (fun j =>
    decide (ConsensusEquality.root m (atIndex a j) = ConsensusEquality.root m a.query ∧
      SeenSize.ethRead m (atIndex a j+56) 8 = SeenSize.ethRead m (a.query+48) 8))).getD missing

def ref (m : Memory) (a : Args) : Nat := lookup m a 0 a.count

def hit (m : Memory) (a : Args) (i : Nat) : Prop :=
  u64At m (atIndex a i) = u64At m a.query ∧
  u64At m (atIndex a i+8) = u64At m (a.query+8) ∧
  u64At m (atIndex a i+16) = u64At m (a.query+16) ∧
  u64At m (atIndex a i+24) = u64At m (a.query+24) ∧
  u64At m (atIndex a i+56) = u64At m (a.query+48)

instance (m : Memory) (a : Args) (i : Nat) : Decidable (hit m a i) := by
  unfold hit
  infer_instance

theorem key_eq (m : Memory) (a : Args) (i : Nat) :
    ConsensusEquality.root m (atIndex a i) = ConsensusEquality.root m a.query ∧
    SeenSize.ethRead m (atIndex a i+56) 8 = SeenSize.ethRead m (a.query+48) 8 ↔ hit m a i := by
  rw [ConsensusEquality.root_eq]
  simp only [ConsensusEquality.words,Nat.add_assoc,Bool.and_eq_true,decide_eq_true_eq,and_true,and_assoc,hit]
  rw [SeenSize.ethRead_eq,SeenSize.ethRead_eq]
  rfl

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

theorem fitAt {m : Memory} {a : Args} (_h : Entry m a) {i : Nat} (lt : i < a.count) :
    i*a.stride + 64 ≤ span a := by
  unfold span
  split
  · omega
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _

theorem insideTable (a : Args) (h : a.count > 0) (room : 64 ≤ a.stride) :
    span a ≤ a.count*a.stride := by
  unfold span
  split
  · omega
  have eq : (a.count-1)*a.stride + a.stride = a.count*a.stride := by
    rw [← Nat.succ_mul,show (a.count-1).succ = a.count by omega]
  omega

theorem nextIndex (a : Args) (i : Nat) :
    atIndex a i + a.stride = atIndex a (i+1) := by
  simp only [atIndex,Nat.succ_mul,Nat.add_assoc]

theorem alignedAt {m : Memory} {a : Args} (h : Entry m a) (i : Nat) :
    atIndex a i % 8 = 0 := by
  simp [atIndex,Nat.add_mod,Nat.mul_mod,h.tableAligned,h.strideAligned]

theorem word (m : Memory) (p : Nat) : (addr (u64At m p)).toNat = u64At m p :=
  Nat.mod_eq_of_lt (SeenSize.u64At_lt m p)

def mismatch (m : Memory) (a : Args) (i : Nat) : BitVec 64 :=
  (addr (u64At m (atIndex a i)) ^^^ addr (u64At m a.query)) |||
  (addr (u64At m (atIndex a i+8)) ^^^ addr (u64At m (a.query+8))) |||
  (addr (u64At m (atIndex a i+16)) ^^^ addr (u64At m (a.query+16))) |||
  (addr (u64At m (atIndex a i+24)) ^^^ addr (u64At m (a.query+24))) |||
  (addr (u64At m (atIndex a i+56)) ^^^ addr (u64At m (a.query+48)))

theorem hit_iff (m : Memory) (a : Args) (i : Nat) :
    mismatch m a i = 0#64 ↔ hit m a i := by
  simp only [mismatch,BitVec.or_eq_zero_iff,BitVec.xor_eq_zero_iff,and_assoc]
  simp only [← BitVec.toNat_inj,word,hit]

def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧ HoldsU64 m' a.out (ref m a)

def spec : Spec Args where
  name := "lantern_node_children"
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

end Lantern.Reference.NodeChildren
