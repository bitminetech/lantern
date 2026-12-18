import LanternReference.StateCacheSize

namespace Lantern.Reference.StateCacheInit

open Lantern.Models Lantern.Contract

/-- Only the first two addresses are ABI parameters. The image selects the
preset, fork and table. The remaining values name the two input words. -/
structure Args where
  preset : Preset
  fork : Fork
  validators : Nat
  cache : Nat
  count : Nat
  table : Nat
  room : Nat

def argsList (a : Args) := [a.validators,a.cache]

def Args.seed (a : Args) : StateCacheSize.Args :=
  ⟨a.preset,a.fork,a.validators,a.cache,a.count,a.table⟩

def Args.plan (a : Args) (slot : Nat) (fill : Bool) : SrLayout.Args :=
  ⟨a.preset,a.fork,a.validators,a.table,slot,if fill then a.cache+24 else 0,a.count⟩

def Args.rows (a : Args) := SrLayout.tableFor a.preset a.fork
def Args.need (a : Args) := StateCacheSize.required a.seed

structure Entry (m : Memory) (a : Args) : Prop where
  input : StateCacheSize.Entry m a.seed
  extent : 8 ≤ a.room
  roomFit : Fits a.cache a.room
  roomEq : HoldsU64 m a.cache a.room
  apartCount : Apart a.cache a.room a.validators 8
  apartTable : Apart a.cache a.room a.table (SrLayout.header a.rows)

def Readable (a : Args) (q : Address) :=
  StateCacheSize.Readable a.seed q ∨ Within a.cache 8 q

abbrev Writable (a : Args) := Within a.cache a.room

def result (m : Memory) (a : Args) (v : Nat) (b : Memory) :=
  if a.need ≤ a.room then
    v = Status.OK ∧ HoldsU64 b a.cache a.room ∧
    HoldsU64 b (a.cache+8) a.count ∧ HoldsU64 b (a.cache+16) 0 ∧
    SrLayout.Written b (a.cache+24) (SrLayout.headers a.count (SrLayout.header a.rows) a.rows) ∧
    SrLayout.Contents m b a.cache a.count (SrLayout.header a.rows) a.rows ∧
    SameBytes m b (a.cache+a.need) (a.room-a.need)
  else v = Status.BUFFER_TOO_SMALL ∧ SameBytes m b a.cache a.room

def budget (a : Args) := 48 + 2 * SrLayout.budget a.seed.plan

def spec : Spec Args where
  name := "lantern_state_cache_init"
  entry := Entry
  readable := fun _ => Readable
  writable := fun _ => Writable
  state := fun _ _ _ => False
  resourceFootprint := fun _ _ _ => False
  result := result
  sufficient := fun _ a => a.need ≤ a.room
  secret := fun _ _ _ => False
  callees := ["lantern_sr_layout"]
  effects := fun _ _ _ es => es = []
  stackBound
    | .x86_64, _, _ => 144
    | _, _, _ => 48

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a v b _ enough h
  change a.need ≤ a.room at enough
  change result m a v b at h
  rw [result,ite_eq_left enough] at h
  rw [h.1]
  decide

abbrev ControlTrace (machine : Machine Args)
    (executed : machine.Env → machine.Final → List Address → Prop) : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Address), Entry m₁ a → Entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    executed e₁ f₁ pcs₁ → executed e₂ f₂ pcs₂ → pcs₁ = pcs₂

end Lantern.Reference.StateCacheInit
