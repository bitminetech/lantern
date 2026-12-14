import LanternReference.ConsensusEquality
import LanternReference.SeenSize

namespace Lantern.Reference.SeenFindHeader

open Lantern.Models Lantern.Contract

/-- The caller supplies the occupied extent and record boundaries, independently
of the bytes. Entry checks the boundaries against the encoded header lengths. -/
structure Args where
  preset : Preset
  table : Nat
  query : Nat
  out : Nat
  count : Nat
  bytes : Nat
  ends : List Nat
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.table,a.query,a.out]

def Readable (a : Args) (p : Address) :=
  Within a.table a.bytes p ∨ Within a.query 40 p

def pos (a : Args) : Nat → Nat
  | 0 => 0
  | i+1 => a.ends[i]?.getD 0

def atIndex (a : Args) (i : Nat) := a.table + pos a i

def width (m : Memory) (a : Args) (i : Nat) :=
  SeenSize.ethRead m (atIndex a i + 64) 8 + 64

structure Entry (m : Memory) (a : Args) : Prop where
  tableAligned : a.table % 8 = 0
  tableFit : Fits a.table a.bytes
  queryAligned : a.query % 8 = 0
  queryFit : Fits a.query 40
  outAligned : a.out % 8 = 0
  outFits : Fits a.out 8
  apartTable : Apart a.out 8 a.table a.bytes
  apartQuery : Apart a.out 8 a.query 40
  bytesEq : u64At m (a.query+32) = a.bytes
  last : pos a a.count = a.bytes
  valid : ∀ i, i < a.count → pos a i % 8 = 0 ∧
    8 ≤ u64At m (atIndex a i + 64) ∧ width m a i % 8 = 0 ∧
    pos a i + width m a i = pos a (i+1)

def missing : Nat := 2^64 - 1

/-- Find the first matching ETHLIB Root and report its byte offset. -/
def lookup (m : Memory) (a : Args) (first n : Nat) : Nat :=
  (((List.range' first n).find? (fun j =>
    decide (ConsensusEquality.root m (atIndex a j) = ConsensusEquality.root m a.query))).map (pos a)).getD missing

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
    search m a i (n+1) = if hit m a i then pos a i else search m a (i+1) n := by
  by_cases h : hit m a i <;> simp [search,lookup,List.range'_succ,key_eq,h]

theorem ref_eq (m : Memory) (a : Args) : ref m a = search m a 0 a.count := rfl

theorem bytesBound {m : Memory} {a : Args} (h : Entry m a) : a.bytes < 2^64 :=
  h.bytesEq ▸ SeenSize.u64At_lt m (a.query+32)

theorem widthEq (m : Memory) (a : Args) (i : Nat) :
    width m a i = u64At m (atIndex a i + 64) + 64 := by
  simp only [width,SeenSize.ethRead_eq,u64At]

theorem nextPos {m : Memory} {a : Args} (h : Entry m a) {i : Nat} (lt : i < a.count) :
    pos a i + width m a i = pos a (i+1) := (h.valid i lt).2.2.2

theorem nextIndex {m : Memory} {a : Args} (h : Entry m a) {i : Nat} (lt : i < a.count) :
    atIndex a i + width m a i = atIndex a (i+1) := by
  rw [atIndex, Nat.add_assoc,nextPos h lt]; rfl

theorem posLe {m : Memory} {a : Args} (h : Entry m a) {i : Nat} (le : i ≤ a.count) :
    pos a i ≤ a.bytes := by
  suffices ∀ n j, j+n = a.count → pos a j ≤ a.bytes from this (a.count-i) i (by omega)
  intro n
  induction n with
  | zero => intro j hj; rw [show j = a.count by omega,h.last]; exact Nat.le_refl _
  | succ n ih =>
    intro j hj
    have := nextPos h (by omega : j < a.count)
    have := ih (j+1) (by omega)
    omega

theorem fitAt {m : Memory} {a : Args} (h : Entry m a) {i : Nat} (lt : i < a.count) :
    pos a i + 72 ≤ a.bytes := by
  have := posLe h (show i+1 ≤ a.count from lt)
  have nx := nextPos h lt
  have sz := (h.valid i lt).2.1
  rw [widthEq] at nx
  omega

theorem posBound {m : Memory} {a : Args} (h : Entry m a) {i : Nat} (le : i ≤ a.count) :
    pos a i < 2^64 := Nat.lt_of_le_of_lt (posLe h le) (bytesBound h)

theorem beforeEnd {m : Memory} {a : Args} (h : Entry m a) {i : Nat} (le : i ≤ a.count) :
    pos a i < a.bytes ↔ i < a.count := by
  by_cases lt : i < a.count
  · have := fitAt h lt; omega
  · rw [show i = a.count by omega,h.last];simp

theorem alignedAt {m : Memory} {a : Args} (h : Entry m a) {i : Nat} (lt : i < a.count) :
    atIndex a i % 8 = 0 := by
  simp [atIndex,Nat.add_mod,h.tableAligned,(h.valid i lt).1]

theorem searchBound {m : Memory} {a : Args} (h : Entry m a) (i n : Nat)
    (total : i+n = a.count) : search m a i n < 2^64 := by
  induction n generalizing i with
  | zero => rw [empty]; decide
  | succ k ih =>
    rw [more]
    split
    · exact posBound h (by omega)
    · exact ih (i+1) (by omega)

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
  name := "lantern_seen_find_header"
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

end Lantern.Reference.SeenFindHeader
