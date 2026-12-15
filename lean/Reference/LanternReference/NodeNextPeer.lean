import EthLib.Base.Proofs.ByteOrder
import LanternReference.SeenSize

namespace Lantern.Reference.NodeNextPeer

open Lantern.Models Lantern.Contract EthLib.Base

-- The owner establishes the table extent independently of the query word.
structure Args where
  preset : Preset
  table : Nat
  query : Nat
  out : Nat
  count : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.table,a.query,a.out]

def Readable (a : Args) (p : Address) :=
  Within a.table (a.count*240) p ∨ Within a.query 48 p

structure Entry (m : Memory) (a : Args) : Prop where
  tableAligned : a.table % 8 = 0
  tableFit : Fits a.table (a.count*240)
  queryAligned : a.query % 8 = 0
  queryFit : Fits a.query 48
  outAligned : a.out % 8 = 0
  outFits : Fits a.out 8
  apartTable : Apart a.out 8 a.table (a.count*240)
  apartQuery : Apart a.out 8 a.query 48
  countEq : u64At m a.query = a.count

def missing : Nat := 2^64 - 1

def atIndex (a : Args) (i : Nat) := a.table + i*240

/-- Lantern's NodePeer records use padded, little-endian fields. The caller
requests Status (1) or Status with MetaData (5) and sets an inclusive upper
bound of UINT64_MAX on earliest_slot when it is unconstrained. -/
def accepts (read : Nat → Nat) (a : Args) (i : Nat) : Prop :=
  (read (atIndex a i + 16) &&& read (a.query + 16)) = read (a.query + 16) ∧
  read (atIndex a i + 24) = read (a.query + 24) ∧
  read (a.query + 32) ≤ read (atIndex a i + 104) ∧
  read (atIndex a i + 112) ≤ read (a.query + 40)

instance (read : Nat → Nat) (a : Args) (i : Nat) : Decidable (accepts read a i) := by
  unfold accepts
  infer_instance

def order (count i : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => i :: order count ((i+1)%count) n

theorem order_eq (count i n : Nat) (lt : i < count) :
    order count i n = (List.range' i n).map (· % count) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [order,List.range'_succ,List.map_cons,Nat.mod_eq_of_lt lt,ih _ (Nat.mod_lt _ (by omega))]
    congr 1
    simp only [List.range'_eq_map_range,List.map_map,Function.comp_def,Nat.mod_add_mod]

def ref (m : Memory) (a : Args) : Nat :=
  let read := fun p => SeenSize.ethRead m p 8
  let peers := (List.range' (read (a.query+8)) a.count).map (· % a.count)
  (peers.find? (fun j => decide (accepts read a j))).getD missing

abbrev hit (m : Memory) (a : Args) := accepts (u64At m) a
def start (m : Memory) (a : Args) := u64At m (a.query+8) % a.count

def search (m : Memory) (a : Args) (i n : Nat) :=
  ((order a.count i n).find? (fun j => decide (hit m a j))).getD missing

theorem empty (m : Memory) (a : Args) (i : Nat) : search m a i 0 = missing := rfl

theorem more (m : Memory) (a : Args) (i n : Nat) :
    search m a i (n+1) = if hit m a i then i else search m a ((i+1)%a.count) n := by
  by_cases h : hit m a i <;> simp [search,order,h]

theorem ref_eq (m : Memory) (a : Args) : ref m a = search m a (start m a) a.count := by
  by_cases h : a.count = 0
  · simp [ref,search,h,order]
  unfold search start ref
  rw [order_eq _ _ _ (Nat.mod_lt _ (by omega))]
  simp only [List.range'_eq_map_range,List.map_map,Function.comp_def,Nat.mod_add_mod,
    SeenSize.ethRead_eq,u64At,hit]
  rfl

theorem countBound {m : Memory} {a : Args} (h : Entry m a) : a.count < 2^64 :=
  h.countEq ▸ SeenSize.u64At_lt m a.query

theorem searchBound {m : Memory} {a : Args} (h : Entry m a) (i n : Nat)
    (lt : 0 < n → i < a.count) : search m a i n < 2^64 := by
  induction n generalizing i with
  | zero => rw [empty]; decide
  | succ k ih =>
    have ii := lt (by omega)
    rw [more]
    split
    · have := countBound h; omega
    · exact ih _ (fun _ => Nat.mod_lt _ (by omega))

theorem fitAt {i : Nat} {a : Args} (lt : i < a.count) :
    i*240 + 120 ≤ a.count*240 := by omega

theorem alignedAt {m : Memory} {a : Args} (h : Entry m a) (i : Nat) :
    atIndex a i % 8 = 0 := by
  have := h.tableAligned
  unfold atIndex
  omega

theorem word (m : Memory) (p : Nat) : (addr (u64At m p)).toNat = u64At m p :=
  Nat.mod_eq_of_lt (SeenSize.u64At_lt m p)


theorem mask (m : Memory) (a : Args) (i : Nat) :
    addr (u64At m (atIndex a i + 16)) &&& addr (u64At m (a.query + 16)) =
      addr (u64At m (a.query + 16)) ↔
    (u64At m (atIndex a i + 16) &&& u64At m (a.query + 16)) = u64At m (a.query + 16) := by
  rw [← BitVec.toNat_inj,BitVec.toNat_and,word,word]

theorem remainder (m : Memory) (a : Args) (h : Entry m a) :
    addr (u64At m (a.query+8)) % addr a.count = addr (start m a) := by
  rw [← BitVec.toNat_inj,BitVec.toNat_umod,word]
  have hn : (addr a.count).toNat = a.count := Nat.mod_eq_of_lt (countBound h)
  rw [hn]
  exact (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) (SeenSize.u64At_lt _ _))).symm

def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧ HoldsU64 m' a.out (ref m a)

def spec : Spec Args where
  name := "lantern_node_next_peer"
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

end Lantern.Reference.NodeNextPeer
