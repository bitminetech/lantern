import LanternReference.SigFind

namespace Lantern.Reference.SigFindIndexed

open Lantern.Models Lantern.Contract
open Lantern.Reference.SigFind (Row bytes payload decode missing lookup lookup_cons)

structure Key where
  index : Nat
  data : List Nat
  deriving DecidableEq, Repr

structure Args where
  preset : Preset
  table : Nat
  query : Nat
  indices : Nat
  validators : Nat
  out : Nat
  rows : List Row
  slots : Nat
  keys : List Key
  data : List Nat
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.table,a.query,a.indices,a.validators,a.out]
def extent (a : Args) := 16 + SigFind.bytes a.rows
def indexSize (a : Args) := 8 * a.keys.length
def bankSize (a : Args) := 128 * a.slots
def Readable (a : Args) (q : Address) :=
  Within a.table (extent a) q ∨ Within a.query 136 q ∨
  Within a.indices (indexSize a) q ∨ Within a.validators (bankSize a) q
def Writable (a : Args) (q : Address) := Within a.out 8 q

/-- Decode indices with ETHLIB byte order and project the six key words
from each validator in the original index order. -/
def readKeys (m : Memory) (a : Args) (j : Nat) : Nat → List Key
  | 0 => []
  | n+1 =>
    let i := SeenSize.ethRead m (a.indices + 8*j) 8
    ⟨i,payload m (a.validators+128*i) 6⟩ :: readKeys m a (j+1) n

structure Entry (m : Memory) (a : Args) : Prop where
  tableAligned : a.table % 8 = 0
  tableFit : Fits a.table (extent a)
  queryAligned : a.query % 8 = 0
  queryFit : Fits a.query 136
  indexAligned : a.indices % 8 = 0
  indexFit : Fits a.indices (indexSize a)
  bankAligned : a.validators % 8 = 0
  bankFit : Fits a.validators (bankSize a)
  outAligned : a.out % 8 = 0
  outFits : Fits a.out 8
  apartTable : Apart a.out 8 a.table (extent a)
  apartQuery : Apart a.out 8 a.query 136
  apartIndices : Apart a.out 8 a.indices (indexSize a)
  apartBank : Apart a.out 8 a.validators (bankSize a)
  used : u64At m a.table = SigFind.bytes a.rows
  count : u64At m a.query = a.keys.length
  contents : payload m (a.query+8) 16 = a.data
  entries : decode m (a.table+16) a.rows = a.rows
  selection : readKeys m a 0 a.keys.length = a.keys
  indicesInRange : ∀ k ∈ a.keys, k.index < a.slots

def ref (m : Memory) (a : Args) :=
  lookup (SeenSize.ethRead m a.query 8)
    (payload m (a.query+8) 16 ++ (readKeys m a 0 a.keys.length).flatMap Key.data)
    (decode m (a.table+16) a.rows)

theorem agrees {m : Memory} {a : Args} (he : Entry m a) :
    ref m a = lookup a.keys.length (a.data ++ a.keys.flatMap Key.data) a.rows := by
  have h : SeenSize.ethRead m a.query 8 = a.keys.length := by rw [SeenSize.ethRead_eq];exact he.count
  rw [ref,h,he.contents,he.entries,he.selection]

def result (m : Memory) (a : Args) (status : Nat) (f : Memory) : Prop :=
  status = Status.OK ∧ HoldsU64 f a.out (ref m a)

def Post (m : Memory) (a : Args) (status : Nat) (f : Memory) :=
  result m a status f ∧ ∀ q, ¬Writable a q → f q = m q

def spec : Spec Args where
  name := "lantern_sig_find_indexed"
  entry := Entry
  readable := fun _ a => Readable a
  writable := fun _ a => Writable a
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
  intro m a status f _ _ h
  change result m a status f at h
  unfold result at h
  rw [h.1];decide

abbrev ControlTrace (machine : Machine Args)
    (executed : machine.Env → machine.Final → List Address → Prop) : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Address), Entry m₁ a → Entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    executed e₁ f₁ pcs₁ → executed e₂ f₂ pcs₂ → pcs₁ = pcs₂

end Lantern.Reference.SigFindIndexed
