import EthLib.Consensus.Types
import EthLib.Base.Proofs.ByteOrder
import LanternReference.SeenSize

namespace Lantern.Reference.NodeVoteDue

open Lantern.Models Lantern.Contract EthLib.Base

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

def argsList (a : Args) := [a.table,a.query,a.out]

def span (a : Args) := if a.count = 0 then 0 else (a.count-1)*a.stride + 16

def Readable (a : Args) (p : Address) :=
  Within a.table (span a) p ∨ Within a.query 24 p

structure Entry (m : Memory) (a : Args) : Prop where
  tableAligned : a.table % 8 = 0
  tableFit : Fits a.table (span a)
  queryAligned : a.query % 8 = 0
  queryFit : Fits a.query 24
  outAligned : a.out % 8 = 0
  outFits : Fits a.out 8
  apartTable : Apart a.out 8 a.table (span a)
  apartQuery : Apart a.out 8 a.query 24
  countEq : u64At m (a.query+8) = a.count
  strideEq : u64At m (a.query+16) = a.stride
  strideAligned : a.stride % 8 = 0
  room : 0 < a.count → 16 ≤ a.stride

def missing : Nat := 2^64 - 1

def atIndex (a : Args) (i : Nat) := a.table + i*a.stride

/-- The first queued vote with a slot at or before the last completed slot. -/
def lookup (limit : Nat) (slot state : Nat → Nat) (first n : Nat) : Nat :=
  ((List.range' first n).find? (fun j => decide (slot j ≤ limit) && state j == 6)).getD missing

def slotAt (m : Memory) (p : Nat) : EthLib.Consensus.Slot :=
  UInt64.ofNat (SeenSize.ethRead m p 8)

theorem slotRead (m : Memory) (p : Nat) : (slotAt m p).toNat = u64At m p := by
  rw [slotAt,SeenSize.ethRead_eq]
  exact UInt64.toNat_ofNat_of_lt' (SeenSize.u64At_lt m p)

def ref (m : Memory) (a : Args) : Nat :=
  lookup (slotAt m a.query).toNat (fun i => (slotAt m (atIndex a i + 8)).toNat)
    (fun i => SeenSize.ethRead m (atIndex a i) 8) 0 a.count

def hit (m : Memory) (a : Args) (i : Nat) : Prop :=
  u64At m (atIndex a i + 8) ≤ u64At m a.query ∧ u64At m (atIndex a i) = 6

instance (m : Memory) (a : Args) (i : Nat) : Decidable (hit m a i) := by
  unfold hit
  infer_instance

def search (m : Memory) (a : Args) (i n : Nat) :=
  lookup (u64At m a.query) (fun j => u64At m (atIndex a j + 8))
    (fun j => u64At m (atIndex a j)) i n

theorem empty (m : Memory) (a : Args) (i : Nat) : search m a i 0 = missing := rfl

theorem more (m : Memory) (a : Args) (i n : Nat) :
    search m a i (n+1) = if hit m a i then i else search m a (i+1) n := by
  by_cases eq : u64At m (atIndex a i + 8) ≤ u64At m a.query <;>
    by_cases st : u64At m (atIndex a i) = 6 <;>
    simp [search,lookup,List.range'_succ,hit,eq,st]

theorem ref_eq (m : Memory) (a : Args) : ref m a = search m a 0 a.count := by
  simp only [ref,search,slotRead,SeenSize.ethRead_eq,u64At]

theorem countBound {m : Memory} {a : Args} (h : Entry m a) : a.count < 2^64 :=
  h.countEq ▸ SeenSize.u64At_lt m (a.query+8)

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
    i*a.stride + 16 ≤ span a := by
  unfold span
  split
  · omega
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _

theorem nextIndex (a : Args) (i : Nat) :
    atIndex a i + a.stride = atIndex a (i+1) := by
  simp only [atIndex,Nat.succ_mul,Nat.add_assoc]

theorem alignedAt {m : Memory} {a : Args} (h : Entry m a) (i : Nat) :
    atIndex a i % 8 = 0 := by
  simp [atIndex,Nat.add_mod,Nat.mul_mod,h.tableAligned,h.strideAligned]

theorem word (m : Memory) (p : Nat) : (addr (u64At m p)).toNat = u64At m p :=
  Nat.mod_eq_of_lt (SeenSize.u64At_lt m p)

def later (x y : BitVec 64) : BitVec 64 := if y.toNat < x.toNat then 1 else 0

def mismatch (m : Memory) (a : Args) (i : Nat) : BitVec 64 :=
  later (addr (u64At m (atIndex a i + 8))) (addr (u64At m a.query)) |||
    (addr (u64At m (atIndex a i)) ^^^ 6#64)

theorem hit_iff (m : Memory) (a : Args) (i : Nat) :
    mismatch m a i = 0#64 ↔ hit m a i := by
  rw [mismatch,BitVec.or_eq_zero_iff,BitVec.xor_eq_zero_iff,later,word,word,hit]
  apply and_congr
  · split <;> simp_all <;> omega
  · rw [← BitVec.toNat_inj,word]
    rfl

def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧ HoldsU64 m' a.out (ref m a)

def spec : Spec Args where
  name := "lantern_node_vote_due"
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

end Lantern.Reference.NodeVoteDue
