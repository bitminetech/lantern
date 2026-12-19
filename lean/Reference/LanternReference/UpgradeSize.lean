import LanternReference.StateCopySize
import LanternReference.UpgradeDepositCount
import LanternReference.UpgradeBuilderCount

namespace Lantern.Reference.UpgradeSize

open Lantern.Models Lantern.Contract
open GenesisSize (ethPreset)
open StateCopySize (Row)


def previous : Fork → Fork
  | .phase0 => .phase0
  | .altair => .phase0
  | .bellatrix => .altair
  | .capella => .bellatrix
  | .deneb => .capella
  | .electra => .deneb
  | .fulu => .electra
  | .gloas => .fulu

def validators (p : Preset) := 296 + 64 * (ethPreset p).SLOTS_PER_HISTORICAL_ROOT.toNat

/-- For each post-fork part, use the corresponding pre-fork count.
Altair allocates three arrays using the validator count. New lists start
empty. Header, bid and withdrawal storage use the post-fork minimum. -/
def rows (p : Preset) (f : Fork) : List Row :=
  let old := StateCopySize.rows p (previous f)
  (StateCopySize.rows p f).zipIdx.map fun (row,i) =>
    let j := if f = .gloas ∧ i ≥ 7 then i+1 else i
    if row.width = 0 ∨ old.length ≤ j ∧ f ≠ .altair then
      {row with field := validators p, stride := 0}
    else if f = .altair ∧ i ≥ 4 then {row with field := validators p}
    else {row with field := (old[j]?.getD row).field}

structure Record where
  activation : Nat
  credential : BitVec 8
  balance : Nat

structure Part where
  row : Row
  count : Nat
  extra : Nat
  deriving Repr

def Part.used (p : Part) :=
  p.count * p.row.stride

def Part.request (p : Part) := p.extra * p.row.width

def Part.space (p : Part) := roundUp8 (max (p.used + p.request) p.row.minimum)

def required (n : Nat) : List Part → Nat
  | [] => n
  | p::tail => required (n + p.space) tail

structure Args where
  preset : Preset
  fork : Fork
  state : Nat
  extent : Nat
  room : Nat
  size : Nat
  table : Nat
  parts : List Part
  offset : Nat
  balances : Nat
  count : Nat
  record : Nat → Record

def argsList (a : Args) := [a.state,a.room,a.size]
def Args.fixed (a : Args) := StateCopySize.fixed a.preset a.fork
def Args.base (a : Args) := required a.fixed a.parts
def Args.field (a : Args) :=
  if a.fork = .electra then validators a.preset
  else if a.fork = .gloas then StateCopySize.fixed a.preset .altair + 96 else 0
def Args.other (a : Args) := if a.fork = .electra then validators a.preset + 16 else 0
def Args.threshold (a : Args) :=
  if a.fork = .electra then (ethPreset a.preset).MIN_ACTIVATION_BALANCE.toNat else 0
def Args.data (a : Args) := a.state+a.offset
def Args.funds (a : Args) := a.state+a.balances
def Args.stride (a : Args) := if a.other = 0 then 192 else 128
def Args.width (a : Args) := if a.other = 0 then 96 else 192
def Args.item (a : Args) (i : Nat) := a.data+i*a.stride
def Args.pay (a : Args) (i : Nat) := a.funds+i*8

def Args.queued (a : Args) (i : Nat) : Bool :=
  let x := a.record i
  if a.other = 0 then decide (x.credential = 0xb0#8) else
    decide (x.activation = 18446744073709551615) ||
      (decide (x.credential = 2#8) && decide (a.threshold < x.balance))

def Args.rest (a : Args) (i n : Nat) :=
  ((List.range' i n).filter a.queued).length*a.width

def Args.need (a : Args) := a.base + a.rest 0 a.count

def deposits (a : Args) : UpgradeDepositCount.Args :=
  ⟨a.preset,a.data,a.state+a.field,a.funds,a.size,a.count⟩

def builders (a : Args) : UpgradeBuilderCount.Args :=
  ⟨a.preset,a.data,a.state+a.field,a.size,a.count⟩

/-- Both append strides are divisible by eight. The upgrade-specific
ETHLIB filters therefore contribute whole records after room rounding. -/
def ref (m : Memory) (a : Args) :=
  a.base + if a.fork = .electra then UpgradeDepositCount.ref m (deposits a)*192
    else if a.fork = .gloas then UpgradeBuilderCount.ref m (builders a)*96 else 0

def tableBytes (ps : List Part) := 40 + 48 * ps.length

structure Trailer (m : Memory) (a : Args) (t : Nat) : Prop where
  stop : u64At m t = 0
  field : u64At m (t+8) = a.field
  other : u64At m (t+16) = a.other
  threshold : u64At m (t+24) = a.threshold

structure Part.Valid (p : Part) (m : Memory) (a : Args) : Prop where
  nonzero : p.row.field ≠ 0
  fieldAligned : p.row.field%8 = 0
  fieldFit : p.row.field+16 ≤ StateCopySize.fixed a.preset (previous a.fork)
  roomFit : p.row.room+8 ≤ 80
  roomAligned : p.row.room%8 = 0
  countEq : u64At m (a.state+p.row.field+8) = p.count
  extraEq : u64At m (a.room+p.row.room) = p.extra
  covers : p.used ≤ a.extent

def Layout (m : Memory) (a : Args) (t : Nat) : List Part → Prop
  | [] => Trailer m a t
  | p::ps => p.row.Loaded m t ∧ p.Valid m a ∧ Layout m a (t+48) ps

structure Source (m : Memory) (a : Args) : Prop where
  empty : a.field = 0 → a.count = 0
  fit : a.field+16 ≤ a.extent
  aligned : a.field%8 = 0
  pointer : a.field ≠ 0 → u64At m (a.state+a.field) = a.offset
  length : a.field ≠ 0 → u64At m (a.state+a.field+8) = a.count
  dataAligned : a.offset%8 = 0
  bound : a.offset+a.count*a.stride ≤ a.extent
  otherFit : a.other+8 ≤ a.extent
  otherAligned : a.other%8 = 0
  funds : a.other ≠ 0 → u64At m (a.state+a.other) = a.balances
  payAligned : a.balances%8 = 0
  funded : a.other ≠ 0 → a.balances+a.count*8 ≤ a.extent
  credential : ∀ i, i < a.count → m (addr (a.item i+48)) = (a.record i).credential
  activation : a.other ≠ 0 → ∀ i, i < a.count → u64At m (a.item i+104) = (a.record i).activation
  balance : a.other ≠ 0 → ∀ i, i < a.count → u64At m (a.pay i) = (a.record i).balance

structure Entry (m : Memory) (a : Args) : Prop where
  stateFit : Fits a.state a.extent
  roomFit : Fits a.room 80
  sizeFit : Fits a.size 8
  tableFit : Fits a.table (tableBytes a.parts)
  stateAligned : a.state%8 = 0
  roomAligned : a.room%8 = 0
  sizeAligned : a.size%8 = 0
  tableAligned : a.table%8 = 0
  stateSize : u64At m a.state = a.extent
  upgrade : a.fork ≠ .phase0
  source : Source m a
  prefixFits : StateCopySize.fixed a.preset (previous a.fork) ≤ a.extent
  apartState : Apart a.size 8 a.state a.extent
  apartRoom : Apart a.size 8 a.room 80
  apartTable : Apart a.size 8 a.table (tableBytes a.parts)
  fields : a.parts.map Part.row = rows a.preset a.fork
  fixedEq : u64At m a.table = a.fixed
  layout : Layout m a (a.table+8) a.parts

def Readable (a : Args) (q : Address) :=
  Within a.state a.extent q ∨ Within a.room 80 q ∨ Within a.table (tableBytes a.parts) q

def Writable (a : Args) := Within a.size 8

def result (m : Memory) (a : Args) (status : Nat) (b : Memory) :=
  if (ref m a) < 2^64 then status = Status.OK ∧ HoldsU64 b a.size (ref m a)
  else status = Status.INVALID_OVERFLOW ∧ SameBytes m b a.size 8

def budget (a : Args) := 64 + 48*a.parts.length + 24*a.count

def spec : Spec Args where
  name := "lantern_upgrade_size"
  entry := Entry
  readable := fun _ => Readable
  writable := fun _ => Writable
  state := fun _ _ _ => False
  result := result
  sufficient := fun _ _ => True
  secret := fun _ _ _ => False
  callees := []
  stackBound
    | .x86_64, _, _ => 8
    | _, _, _ => 0

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a s b _ _ h
  change result m a s b at h
  unfold result at h
  split at h <;> rw [h.1] <;> decide

abbrev ControlTrace (machine : Machine Args)
    (executed : machine.Env → machine.Final → List Address → Prop) : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Address), Entry m₁ a → Entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    executed e₁ f₁ pcs₁ → executed e₂ f₂ pcs₂ → pcs₁ = pcs₂

end Lantern.Reference.UpgradeSize
