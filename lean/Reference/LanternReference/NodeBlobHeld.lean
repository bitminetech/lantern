import LanternReference.ConsensusEquality
import LanternReference.SeenSize

namespace Lantern.Reference.NodeBlobHeld

open Lantern.Models Lantern.Contract

/-- Count and stride describe the independent extent supplied by the owner
of the table. The caller supplies these in the root query. -/
structure Args where
  preset : Preset
  table : Nat
  query : Nat
  out : Nat
  count : Nat
  stride : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.table,a.query,a.out]

def Readable (a : Args) (p : Address) :=
  Within a.table (a.count*a.stride) p ∨ Within a.query 56 p

structure Entry (m : Memory) (a : Args) : Prop where
  tableAligned : a.table % 8 = 0
  tableFit : Fits a.table (a.count*a.stride)
  queryAligned : a.query % 8 = 0
  queryFit : Fits a.query 56
  outAligned : a.out % 8 = 0
  outFits : Fits a.out 8
  apartTable : Apart a.out 8 a.table (a.count*a.stride)
  apartQuery : Apart a.out 8 a.query 56
  countEq : u64At m (a.query+32) = a.count
  strideEq : u64At m (a.query+40) = a.stride
  strideAligned : a.stride % 8 = 0
  room : 0 < a.count → 64 ≤ a.stride

def atIndex (a : Args) (i : Nat) := a.table + i*a.stride

/-- The sidecar index is a full unsigned word, including indices above 63.
A well-formed cache has at most one valid row for each (root,index) pair.
The fold also specifies the last match for duplicate keys. -/
def matchesKey (m : Memory) (a : Args) (i : Nat) : Prop :=
  ConsensusEquality.root m (atIndex a i) = ConsensusEquality.root m a.query ∧
  SeenSize.ethRead m (atIndex a i+32) 8 = SeenSize.ethRead m (a.query+48) 8 ∧
  SeenSize.ethRead m (atIndex a i+56) 8 = 2

instance (m : Memory) (a : Args) (i : Nat) : Decidable (matchesKey m a i) := by
  unfold matchesKey
  infer_instance

def search (m : Memory) (a : Args) (i n v : Nat) : Nat :=
  (List.range' i n).foldl (fun prev j => if matchesKey m a j then j+1 else prev) v

def ref (m : Memory) (a : Args) := search m a 0 a.count 0

def hit (m : Memory) (a : Args) (i : Nat) : Prop :=
  u64At m (atIndex a i) = u64At m a.query ∧
  u64At m (atIndex a i+8) = u64At m (a.query+8) ∧
  u64At m (atIndex a i+16) = u64At m (a.query+16) ∧
  u64At m (atIndex a i+24) = u64At m (a.query+24) ∧
  u64At m (atIndex a i+32) = u64At m (a.query+48) ∧
  u64At m (atIndex a i+56) = 2

instance (m : Memory) (a : Args) (i : Nat) : Decidable (hit m a i) := by
  unfold hit
  infer_instance


theorem key_eq (m : Memory) (a : Args) (i : Nat) :
    matchesKey m a i ↔ hit m a i := by
  have wordEq (p : Nat) : SeenSize.ethRead m p 8 = u64At m p := by rw [SeenSize.ethRead_eq];rfl
  rw [matchesKey,ConsensusEquality.root_eq]
  simp [ConsensusEquality.words,hit,Nat.add_assoc,and_assoc,wordEq]

theorem empty (m : Memory) (a : Args) (i v : Nat) : search m a i 0 v = v := rfl

theorem more (m : Memory) (a : Args) (i n v : Nat) :
    search m a i (n+1) v = search m a (i+1) n (if hit m a i then i+1 else v) := by
  simp only [search,List.range'_succ,List.foldl_cons,key_eq]

theorem ref_eq (m : Memory) (a : Args) : ref m a = search m a 0 a.count 0 := rfl

theorem countBound {m : Memory} {a : Args} (h : Entry m a) : a.count < 2^64 :=
  h.countEq ▸ SeenSize.u64At_lt m (a.query+32)

theorem searchBound {m : Memory} {a : Args} (h : Entry m a) (i n : Nat)
    (total : i+n = a.count) : search m a i n 0 < 2^64 := by
  have aux (j k v : Nat) (sum : j+k = a.count) (le : v ≤ j) : search m a j k v ≤ a.count := by
    induction k generalizing j v with
    | zero => rw [empty];omega
    | succ k ih =>
      rw [more]
      apply ih <;> first | omega | split <;> omega
  exact Nat.lt_of_le_of_lt (aux i n 0 total (Nat.zero_le _)) (countBound h)

theorem fitAt {m : Memory} {a : Args} (h : Entry m a) {i : Nat} (lt : i < a.count) :
    i*a.stride + 64 ≤ a.count*a.stride := by
  have le := Nat.mul_le_mul_right a.stride (show i+1 ≤ a.count from lt)
  rw [Nat.succ_mul] at le
  have := h.room (by omega)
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
  (addr (u64At m (atIndex a i+32)) ^^^ addr (u64At m (a.query+48))) |||
  (addr (u64At m (atIndex a i+56)) ^^^ 2#64)

theorem hit_iff (m : Memory) (a : Args) (i : Nat) :
    mismatch m a i = 0#64 ↔ hit m a i := by
  simp only [mismatch,BitVec.or_eq_zero_iff,BitVec.xor_eq_zero_iff,and_assoc]
  simp only [← BitVec.toNat_inj,word,hit]
  <;> rfl

def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧ HoldsU64 m' a.out (ref m a)

def spec : Spec Args where
  name := "lantern_node_blob_held"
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

end Lantern.Reference.NodeBlobHeld
