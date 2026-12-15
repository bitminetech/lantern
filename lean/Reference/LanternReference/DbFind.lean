import EthLib.Base.Proofs.ByteOrder
import LanternReference.SeenSize

namespace Lantern.Reference.DbFind

open Lantern.Models Lantern.Contract EthLib.Base

-- The Db owner supplies the accessible extent and checked part descriptors.
structure Args where
  preset : Preset
  table : Nat
  query : Nat
  out : Nat
  count : Nat
  extent : Nat
  slots : Nat
  capacity : Nat
  roots : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.table,a.query,a.out]
def Readable (a : Args) (p : Address) :=
  Within a.table a.extent p ∨ Within a.query 32 p

def bucket (a : Args) (i : Nat) := a.table + a.roots + i*8
def slot (a : Args) (j : Nat) := a.table + a.slots + j*104
def stored (m : Memory) (a : Args) (i : Nat) := u64At m (bucket a i)
def index (m : Memory) (a : Args) (i : Nat) := stored m a i - 1
def rowBase (m : Memory) (a : Args) (i : Nat) := slot a (index m a i)

structure Entry (m : Memory) (a : Args) : Prop where
  tableAligned : a.table % 8 = 0
  tableFit : Fits a.table a.extent
  queryAligned : a.query % 8 = 0
  queryFit : Fits a.query 32
  outAligned : a.out % 8 = 0
  outFits : Fits a.out 8
  apartTable : Apart a.out 8 a.table a.extent
  apartQuery : Apart a.out 8 a.query 32
  slotsEq : u64At m (a.table+24) = a.slots
  rootsEq : u64At m (a.table+40) = a.roots
  countEq : u64At m (a.table+48) = a.count
  slotsAligned : a.slots % 8 = 0
  rootsAligned : a.roots % 8 = 0
  header : 64 ≤ a.slots
  slotRoom : a.slots + a.capacity*104 ≤ a.roots
  room : a.roots + a.count*8 ≤ a.extent
  power : ∃ w, a.count = 2^w
  valid : ∀ i, i < a.count → stored m a i ≤ a.capacity

def missing : Nat := 2^64 - 1

/-- Equality of all 32 bytes, decoded as four little-endian words. -/
def matchesRoot (read : Nat → Nat) (a : Args) (j : Nat) : Prop :=
  read (slot a j+0) = read (a.query+0) ∧ read (slot a j+8) = read (a.query+8) ∧
  read (slot a j+16) = read (a.query+16) ∧ read (slot a j+24) = read (a.query+24)

instance (read : Nat → Nat) (a : Args) (j : Nat) : Decidable (matchesRoot read a j) := by
  unfold matchesRoot;infer_instance

/-- Probe the Db index in insertion order. Zero terminates a cluster.
Nonzero buckets encode slot indices plus one. -/
def lookup (read : Nat → Nat) (a : Args) : List Nat → Nat
  | [] => missing
  | i :: is =>
    let b := read (bucket a i)
    if b = 0 then missing else
      if matchesRoot read a (b-1) then b-1 else lookup read a is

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
  lookup read a ((List.range' (read a.query) a.count).map (· % a.count))

def start (m : Memory) (a : Args) := u64At m a.query % a.count
abbrev hit (m : Memory) (a : Args) (i : Nat) := matchesRoot (u64At m) a (index m a i)
def search (m : Memory) (a : Args) (i n : Nat) :=
  lookup (u64At m) a (order a.count i n)

variable {m : Memory} {a : Args}

theorem Entry.positive (h : Entry m a) : 0 < a.count := by
  obtain ⟨w,hw⟩ := h.power
  rw [hw]
  exact Nat.pow_pos (by decide)

theorem countBound (h : Entry m a) : a.count < 2^64 :=
  h.countEq ▸ SeenSize.u64At_lt m (a.table+48)

theorem ref_eq (m : Memory) (a : Args) (h : Entry m a) :
    ref m a = search m a (start m a) a.count := by
  unfold search start ref
  rw [order_eq _ _ _ (Nat.mod_lt _ h.positive)]
  simp only [List.range'_eq_map_range,List.map_map,Function.comp_def,Nat.mod_add_mod,
    SeenSize.ethRead_eq,u64At]
  rfl

theorem empty (m : Memory) (a : Args) (i : Nat) : search m a i 0 = missing := rfl

theorem more (m : Memory) (a : Args) (i n : Nat) :
    search m a i (n+1) = if stored m a i = 0 then missing else
      if hit m a i then index m a i else search m a ((i+1)%a.count) n := by
  rw [search,order,lookup];rfl

theorem indexBound (m : Memory) (a : Args) (i : Nat) : index m a i < 2^64 := by
  have := SeenSize.u64At_lt m (bucket a i)
  unfold index stored
  omega

theorem searchBound (m : Memory) (a : Args) (i n : Nat) : search m a i n < 2^64 := by
  induction n generalizing i with
  | zero => rw [empty];decide
  | succ n ih =>
    rw [more]
    split
    · decide
    split
    · exact indexBound ..
    · exact ih _

theorem fitBucket (he : Entry m a) {i : Nat} (lt : i < a.count) :
    a.roots + i*8+8 ≤ a.extent := by have := he.room;omega

theorem fitRow (he : Entry m a) {i : Nat} (lt : i < a.count) (nz : stored m a i ≠ 0) :
    a.slots + index m a i*104 + 32 ≤ a.extent := by
  have := he.valid i lt
  have := he.room
  have := he.slotRoom
  unfold index
  omega

theorem Entry.headerFit (he : Entry m a) : 64 ≤ a.extent := by
  have := he.room
  have := he.slotRoom
  have := he.header
  omega

theorem indexSub (m : Memory) (a : Args) (i : Nat) (nz : stored m a i ≠ 0) :
    addr (stored m a i) - 1#64 = addr (index m a i) := by
  have h : addr (index m a i) + 1#64 = addr (stored m a i) := by
    change addr (index m a i) + addr 1 = _
    rw [← BitVec.ofNat_add,index,Nat.sub_add_cancel (by omega)]
  exact (congrArg (fun v => v - 1#64) h.symm).trans (BitVec.add_sub_cancel _ _)

theorem Entry.mask (h : Entry m a) (v : Nat) :
    addr v &&& (addr a.count - 1) = addr (v % a.count) := by
  have pos := h.positive
  have sub : addr a.count - 1 = addr (a.count-1) := by
    have eq : addr (a.count-1) + 1 = addr a.count := by
      change addr (a.count-1) + addr 1 = _
      rw [← BitVec.ofNat_add,Nat.sub_add_cancel pos]
    exact (congrArg (fun v => v - 1) eq.symm).trans (BitVec.add_sub_cancel _ _)
  rw [sub,← BitVec.ofNat_and]
  obtain ⟨w,hw⟩ := h.power
  rw [hw,Nat.and_two_pow_sub_one_eq_mod]

theorem word (m : Memory) (p : Nat) : (addr (u64At m p)).toNat = u64At m p :=
  Nat.mod_eq_of_lt (SeenSize.u64At_lt m p)


def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧ HoldsU64 m' a.out (ref m a)

def spec : Spec Args where
  name := "lantern_db_find"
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

end Lantern.Reference.DbFind
