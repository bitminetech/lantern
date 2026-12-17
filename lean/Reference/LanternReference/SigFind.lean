import LanternReference.SeenSize

namespace Lantern.Reference.SigFind

open Lantern.Models Lantern.Contract

/-- ETHLIB little-endian words covering the full root, signature and
ordered keys. The descriptor before a stored root is not compared. -/
def payload (m : Memory) (p : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => SeenSize.ethRead m p 8 :: payload m (p+8) n

structure Row where
  valid : Nat
  count : Nat
  data : List Nat
  deriving DecidableEq, Repr

def bytes : List Row → Nat
  | [] => 0
  | r :: rs => 40 + (128 + 48*r.count) + bytes rs

/-- Public decoded inputs. The owner supplies the entry sequence and key
count independently of the embedded byte counts. Entry ties them to memory. -/
structure Args where
  preset : Preset
  table : Nat
  query : Nat
  out : Nat
  rows : List Row
  keys : Nat
  data : List Nat
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.table,a.query,a.out]
def extent (a : Args) := 16 + bytes a.rows
def querySize (a : Args) := 8 + (128 + 48*a.keys)
def Readable (a : Args) (q : Address) :=
  Within a.table (extent a) q ∨ Within a.query (querySize a) q
def Writable (a : Args) (q : Address) := Within a.out 8 q

def decode (m : Memory) (p : Nat) : List Row → List Row
  | [] => []
  | r :: rs =>
    ⟨SeenSize.ethRead m p 8, SeenSize.ethRead m (p+8) 8,
     payload m (p+40) (16 + 6*r.count)⟩ ::
      decode m (p + (40 + (128 + 48*r.count))) rs

structure Entry (m : Memory) (a : Args) : Prop where
  tableAligned : a.table % 8 = 0
  tableFit : Fits a.table (extent a)
  queryAligned : a.query % 8 = 0
  queryFit : Fits a.query (querySize a)
  outAligned : a.out % 8 = 0
  outFits : Fits a.out 8
  apartTable : Apart a.out 8 a.table (extent a)
  apartQuery : Apart a.out 8 a.query (querySize a)
  used : u64At m a.table = bytes a.rows
  count : u64At m a.query = a.keys
  contents : payload m (a.query+8) (16 + 6*a.keys) = a.data
  entries : decode m (a.table+16) a.rows = a.rows

abbrev missing : Nat := 2^64-1

def lookup (keys : Nat) (data : List Nat) (rows : List Row) : Nat :=
  ((rows.find? fun r => decide (r.count = keys ∧ r.valid ≤ 1 ∧ r.data = data)).map Row.valid).getD missing

def ref (m : Memory) (a : Args) :=
  lookup (SeenSize.ethRead m a.query 8) (payload m (a.query+8) (16+6*a.keys))
    (decode m (a.table+16) a.rows)

theorem agrees {m : Memory} {a : Args} (he : Entry m a) :
    ref m a = lookup a.keys a.data a.rows := by
  have h : SeenSize.ethRead m a.query 8 = a.keys := by rw [SeenSize.ethRead_eq];exact he.count
  rw [ref,h,he.contents,he.entries]

theorem lookup_cons (keys : Nat) (data : List Nat) (r : Row) (rs : List Row) :
    lookup keys data (r::rs) = if r.count = keys ∧ r.valid ≤ 1 ∧ r.data = data
      then r.valid else lookup keys data rs := by
  by_cases h : r.count = keys ∧ r.valid ≤ 1 ∧ r.data = data <;> simp [lookup,h]

def result (m : Memory) (a : Args) (status : Nat) (f : Memory) : Prop :=
  status = Status.OK ∧ HoldsU64 f a.out (ref m a)

def Post (m : Memory) (a : Args) (status : Nat) (f : Memory) :=
  result m a status f ∧ ∀ q, ¬Writable a q → f q = m q

def spec : Spec Args where
  name := "lantern_sig_find"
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

end Lantern.Reference.SigFind
