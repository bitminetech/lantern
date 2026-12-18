import LanternReference.StoreSize

namespace Lantern.Reference.SrLayout

open Lantern.Models Lantern.Contract
open StoreSize (parameters)

/-- A field contributes either a fixed number of leaves or one per
group of validators. A progressive field contributes one row per level. -/
structure Row where
  shift : Nat
  fixed : Nat
  width : Nat
  prior : Nat := 0
  limit : Nat := 2^40
  deriving Inhabited, DecidableEq

def constant (n w : Nat) : Row := {shift := 0, fixed := n, width := w}
def variableRow (k w : Nat) : Row := {shift := k, fixed := 0, width := w}
def spine (r : Row) : List Row :=
  (List.range 14).map fun k => {r with prior := (4^k-1)/3, limit := 4^k}

def tableFor (p : Preset) (f : Fork) : List Row :=
  let h := parameters p
  let slots := h.SLOTS_PER_EPOCH.toNat
  let history := constant h.SLOTS_PER_HISTORICAL_ROOT.toNat 0
  let fields := [history, history, constant h.EPOCHS_PER_HISTORICAL_VECTOR.toNat 0,
    constant (h.EPOCHS_PER_SLASHINGS_VECTOR.toNat/4) 0, constant 4096 0,
    constant (h.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat * slots) 72, constant 65536 64]
  let registry := [variableRow 0 128,variableRow 2 0,variableRow 2 0,variableRow 5 0,variableRow 5 0]
  let pending := [constant 262144 192,constant 65536 24,constant 65536 16]
  let lookahead := constant ((h.MIN_SEED_LOOKAHEAD.toNat+1)*slots/4) 0
  if f = .gloas then
    fields ++ [lookahead,constant (2*slots) 56,
      constant ((h.MIN_SEED_LOOKAHEAD.toNat+2)*slots) (8*h.PTC_SIZE.toNat)] ++
    (registry ++ pending ++ [constant 65536 96,constant 65536 40,
      constant h.MAX_WITHDRAWALS_PER_PAYLOAD.toNat 48]).flatMap spine
  else registry ++ fields ++ pending ++ [lookahead]

def Row.bias (r : Row) := 2^r.shift-1

def Row.leaves (r : Row) (n : Nat) :=
  if r.fixed = 0 then (n+r.bias)/2^r.shift else r.fixed

def Row.cap (r : Row) (n : Nat) := min (r.leaves n - r.prior) r.limit

/-- Nodes and dirty words needed for a tree, including its root. -/
def levels (n : Nat) : Nat × Nat :=
  if h : n ≤ 1 then (n,(n+63)/64)
  else
    let rest := levels ((n+1)/2)
    (n+rest.1,(n+63)/64+rest.2)
termination_by n
decreasing_by omega

def Row.dirty (r : Row) (n pos : Nat) := pos + 32*(levels (r.cap n)).1
def Row.afterBits (r : Row) (n pos : Nat) := r.dirty n pos + 8*(levels (r.cap n)).2
def Row.copies (r : Row) (n pos : Nat) := if r.width = 0 then 0 else r.afterBits n pos
def Row.next (r : Row) (n pos : Nat) := r.afterBits n pos + r.cap n * r.width
def Row.fields (r : Row) (n pos : Nat) :=
  [r.cap n,0,pos,r.dirty n pos,r.copies n pos,r.width]

def header (rs : List Row) := 24 + 48*rs.length
def finish (n pos : Nat) : List Row → Nat
  | [] => pos
  | r::rs => finish n (r.next n pos) rs

def headers (n pos : Nat) : List Row → List Nat
  | [] => []
  | r::rs => r.fields n pos ++ headers n (r.next n pos) rs

structure Args where
  preset : Preset
  fork : Fork
  validators : Nat
  table : Nat
  size : Nat
  trees : Nat
  count : Nat

def argsList (a : Args) := [a.validators,a.table,a.size,a.trees]
def Args.rows (a : Args) := tableFor a.preset a.fork
def Args.need (a : Args) := finish a.count (header a.rows) a.rows
def Args.extent (a : Args) := if a.trees = 0 then 0 else a.need-24

def Row.encoded (r : Row) (m : Memory) (p : Nat) :=
  u64At m p = r.bias ∧ u64At m (p+8) = r.shift ∧ u64At m (p+16) = r.fixed ∧
  u64At m (p+24) = r.width ∧ u64At m (p+32) = r.prior ∧ u64At m (p+40) = r.limit

def Encoded (m : Memory) (p : Nat) : List Row → Prop
  | [] => True
  | r::rs => r.encoded m p ∧ Encoded m (p+48) rs

structure Entry (m : Memory) (a : Args) : Prop where
  countFit : Fits a.validators 8
  tableFit : Fits a.table (header a.rows)
  sizeFit : Fits a.size 8
  prefixRoom : a.trees ≠ 0 → 24 ≤ a.trees
  treesFit : Fits a.trees a.extent
  countAligned : a.validators % 8 = 0
  tableAligned : a.table % 8 = 0
  sizeAligned : a.size % 8 = 0
  treesAligned : a.trees % 8 = 0
  sizeCount : Apart a.size 8 a.validators 8
  sizeTable : Apart a.size 8 a.table (header a.rows)
  treesCount : Apart a.trees a.extent a.validators 8
  treesTable : Apart a.trees a.extent a.table (header a.rows)
  treesSize : Apart a.trees a.extent a.size 8
  valid : a.count ≤ (parameters a.preset).VALIDATOR_REGISTRY_LIMIT.toNat
  countEq : u64At m a.validators = a.count
  tableEq : u64At m a.table = header a.rows
  reserved : u64At m (a.table+8) = 0 ∧ u64At m (a.table+16) = 0
  encoded : Encoded m (a.table+24) a.rows

def Readable (a : Args) (q : Address) :=
  Within a.validators 8 q ∨ Within a.table (header a.rows) q

def Writable (a : Args) (q : Address) :=
  Within a.size 8 q ∨ Within a.trees a.extent q

def Written (b : Memory) (p : Nat) : List Nat → Prop
  | [] => True
  | v::vs => HoldsU64 b p v ∧ Written b (p+8) vs

/-- Dirty bits are cleared, while every node and copy byte is preserved. -/
def Contents (m b : Memory) (base n pos : Nat) : List Row → Prop
  | [] => True
  | r::rs =>
    SameBytes m b (base+pos) (32*(levels (r.cap n)).1) ∧
    (∀ i < (levels (r.cap n)).2, u64At b (base+r.dirty n pos+8*i) = 0) ∧
    SameBytes m b (base+r.afterBits n pos) (r.cap n*r.width) ∧
    Contents m b base n (r.next n pos) rs

def result (m : Memory) (a : Args) (v : Nat) (b : Memory) :=
  v = Status.OK ∧ HoldsU64 b a.size a.need ∧ (a.trees ≠ 0 →
    Written b a.trees (headers a.count (header a.rows) a.rows) ∧
    Contents m b (a.trees-24) a.count (header a.rows) a.rows)

def cost (n : Nat) : List Row → Nat
  | [] => 0
  | r::rs => 128 + 16*(levels (r.cap n)).1 + 8*(levels (r.cap n)).2 + cost n rs

def budget (a : Args) := 96 + cost a.count a.rows

def spec : Spec Args where
  name := "lantern_sr_layout"
  entry := Entry
  readable := fun _ => Readable
  writable := fun _ => Writable
  state := fun _ _ _ => False
  resourceFootprint := fun _ _ _ => False
  result := result
  sufficient := fun _ _ => True
  secret := fun _ _ _ => False
  callees := []
  effects := fun _ _ _ es => es = []
  stackBound
    | .x86_64, _, _ => 96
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

end Lantern.Reference.SrLayout
