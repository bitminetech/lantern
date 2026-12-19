import LanternReference.StateCopySize
import LanternReference.ComputeEpochAtSlot

namespace Lantern.Reference.SlotsRoom

open Lantern.Models Lantern.Contract
open GenesisSize (ethPreset)

def deposits : Fork → Bool
  | .electra | .fulu | .gloas => true
  | _ => false

def rate (p : Preset) (f : Fork) :=
  if deposits f then (ethPreset p).MAX_PENDING_DEPOSITS_PER_EPOCH.toNat else 0

def registry (p : Preset) := 296 + 64 * (ethPreset p).SLOTS_PER_HISTORICAL_ROOT.toNat
def previous (p : Preset) (f : Fork) :=
  if f = .phase0 then StateCopySize.fixed p .phase0 - 160 else 0

def batchShift : Preset → Nat
  | .minimal => 6
  | .mainnet => 13

def epochShift := ComputeEpochAtSlot.log2SlotsPerEpoch

def lists (f : Fork) := if f = .phase0 then 13 else 11

def overhead (p : Preset) (f : Fork) :=
  let cfg := ethPreset p
  let members := cfg.SYNC_COMMITTEE_SIZE.toNat
  if f = .phase0 then 24 + 8*cfg.MAX_ATTESTATIONS.toNat*cfg.SLOTS_PER_EPOCH.toNat
  else (24 + 8*members) + (24 + 48*members) + 48*(members+1) + 192*rate p f

def base (p : Preset) (f : Fork) := 1048576 + overhead p f + 24*lists f

/-- Historical growth is per historical batch. Subsequent rows are per epoch. -/
structure Row where
  field : Nat
  following : Nat
  stride : Nat
  added : Nat
  deriving Repr, DecidableEq

def Row.growth (r : Row) := r.stride*r.added
def Row.limit (r : Row) := (2^64-1)/r.growth

def rows (p : Preset) (f : Fork) : List Row :=
  let reg := registry p
  let phase := StateCopySize.fixed p .phase0
  let sync := StateCopySize.fixed p .altair
  let summaries := sync + if f = .gloas then 48 else 32
  let history : Row := match f with
    | .phase0 | .altair | .bellatrix => ⟨reg-112,reg-24,32,1⟩
    | _ => ⟨summaries,if deposits f then summaries+64 else 0,64,1⟩
  let growth := rate p f
  let group : List Row := if deposits f then
    [⟨reg,reg+16,128,growth⟩, ⟨reg+16,phase-160,8,growth⟩,
     ⟨phase-160,phase-144,1,growth⟩, ⟨phase-144,phase,1,growth⟩,
     ⟨phase,if f = .gloas then summaries else sync,8,growth⟩] else []
  let cfg := ethPreset p
  let payments := StateCopySize.fixed p .fulu + 40 + cfg.SLOTS_PER_HISTORICAL_ROOT.toNat/8 +
    112*cfg.SLOTS_PER_EPOCH.toNat
  history :: (group ++ if f = .gloas then [⟨payments,payments+16,40,cfg.SLOTS_PER_EPOCH.toNat⟩] else [])

structure Part where
  row : Row
  first : Nat
  last : Nat
  count : Nat
  deriving Repr

def Part.used (z : Part) := z.count * z.row.stride
def Part.free (z : Part) := z.last - z.first - z.used
def Part.fits (z : Part) (steps : Nat) := steps*z.row.growth ≤ z.free

structure Args where
  preset : Preset
  fork : Fork
  state : Nat
  extent : Nat
  slot : Nat
  scratch : Nat
  extra : Nat
  out : Nat
  table : Nat
  now : Nat
  target : Nat
  available : Nat
  floor : Nat
  validators : Nat
  parts : List Part
  prior : Nat
  current : Nat
  sizes : List Nat

def argsList (a : Args) := [a.state,a.slot,a.scratch,a.extra,a.out]

def Args.epochs (a : Args) :=
  ComputeEpochAtSlot.ref a.preset a.target - ComputeEpochAtSlot.ref a.preset a.now

def Args.batches (a : Args) :=
  let slots := (ethPreset a.preset).SLOTS_PER_HISTORICAL_ROOT.toNat
  a.target / slots - a.now / slots

def Args.projected (a : Args) := a.validators + rate a.preset a.fork * a.epochs
def Args.need (a : Args) := 1048576 + overhead a.preset a.fork + lists a.fork * (24 + 8*a.projected)
def Args.prev (a : Args) := previous a.preset a.fork
def Args.reg (a : Args) := registry a.preset + 8

def rooms (epochs steps : Nat) : List Part → Prop
  | [] => True
  | z::zs => z.fits steps ∧ rooms epochs epochs zs

def enough (a : Args) :=
  max a.floor a.need ≤ a.available ∧ rooms a.epochs a.batches a.parts ∧
    (a.epochs ≠ 0 → a.prev ≠ 0 → a.sizes.sum ≤ a.current-a.prior)

def tableBytes (ps : List Part) := 64 + 40 * ps.length

structure Row.Loaded (r : Row) (m : Memory) (t : Nat) : Prop where
  field : u64At m t = r.field
  following : u64At m (t+8) = r.following
  stride : u64At m (t+16) = r.stride
  growth : u64At m (t+24) = r.growth
  limit : u64At m (t+32) = r.limit

structure Trailer (m : Memory) (a : Args) (t : Nat) : Prop where
  stop : u64At m t = 0
  reg : u64At m (t+8) = a.reg
  rateEq : u64At m (t+16) = rate a.preset a.fork
  scale : u64At m (t+24) = 8*lists a.fork
  fixed : u64At m (t+32) = base a.preset a.fork
  previousEq : u64At m (t+40) = a.prev

structure Part.Valid (z : Part) (m : Memory) (a : Args) : Prop where
  nonzero : z.row.field ≠ 0
  aligned : z.row.field%8 = 0
  fit : z.row.field+16 ≤ a.extent
  nextAligned : z.row.following%8 = 0
  nextFit : z.row.following+8 ≤ a.extent
  firstEq : u64At m (a.state+z.row.field) = z.first
  lastEq : u64At m (a.state+z.row.following) = z.last
  countEq : u64At m (a.state+z.row.field+8) = z.count
  room : z.first+z.used ≤ z.last
  endFit : z.last ≤ a.extent
  positive : 0 < z.row.growth

def Layout (m : Memory) (a : Args) (t : Nat) : List Part → Prop
  | [] => Trailer m a t
  | z::zs => z.row.Loaded m t ∧ z.Valid m a ∧ Layout m a (t+40) zs

def Nested (m : Memory) (p : Nat) : List Nat → Prop
  | [] => True
  | n::ns => u64At m p = n ∧ 8 ≤ n ∧ n%8 = 0 ∧ Nested m (p+n) ns

structure Pending (m : Memory) (a : Args) : Prop where
  aligned : a.prev%8 = 0
  fit : a.prev+32 ≤ a.extent
  prior : u64At m (a.state+a.prev) = a.prior
  current : u64At m (a.state+a.prev+16) = a.current
  count : u64At m (a.state+a.prev+24) = a.sizes.length
  ordered : a.prior ≤ a.current
  dataAligned : a.current%8 = 0
  endFit : a.current+a.sizes.sum ≤ a.extent
  shape : Nested m (a.state+a.current) a.sizes

structure Entry (m : Memory) (a : Args) : Prop where
  stateFit : Fits a.state a.extent
  slotFit : Fits a.slot 8
  scratchFit : Fits a.scratch a.available
  extraFit : Fits a.extra 8
  outFit : Fits a.out 8
  tableFit : Fits a.table (tableBytes a.parts)
  stateAligned : a.state%8 = 0
  slotAligned : a.slot%8 = 0
  scratchAligned : a.scratch%8 = 0
  extraAligned : a.extra%8 = 0
  outAligned : a.out%8 = 0
  tableAligned : a.table%8 = 0
  stateSize : u64At m a.state = a.extent
  scratchSize : u64At m a.scratch = a.available
  header : 8 ≤ a.available
  slotInside : 56 ≤ a.extent
  nowEq : u64At m (a.state+48) = a.now
  targetEq : u64At m a.slot = a.target
  floorEq : u64At m a.extra = a.floor
  regAligned : a.reg%8 = 0
  regFit : a.reg+8 ≤ a.extent
  countEq : u64At m (a.state+a.reg) = a.validators
  regSize : a.validators * 128 ≤ a.extent
  apartState : Apart a.out 8 a.state a.extent
  apartSlot : Apart a.out 8 a.slot 8
  apartScratch : Apart a.out 8 a.scratch a.available
  apartExtra : Apart a.out 8 a.extra 8
  apartTable : Apart a.out 8 a.table (tableBytes a.parts)
  fields : a.parts.map Part.row = rows a.preset a.fork
  epochEq : u64At m a.table = epochShift a.preset
  batchEq : u64At m (a.table+8) = batchShift a.preset
  layout : Layout m a (a.table+16) a.parts
  pending : a.prev ≠ 0 → Pending m a

def Readable (a : Args) (q : Address) :=
  Within a.state a.extent q ∨ Within a.slot 8 q ∨ Within a.scratch 8 q ∨
  Within a.extra 8 q ∨ Within a.table (tableBytes a.parts) q

def Writable (a : Args) := Within a.out 8

instance decidableRooms (epochs steps : Nat) : (ps : List Part) → Decidable (rooms epochs steps ps)
  | [] => isTrue True.intro
  | z::zs => by
    have := decidableRooms epochs epochs zs
    rw [rooms]
    unfold Part.fits
    infer_instance

instance enoughDecidable (a : Args) : Decidable (enough a) := by
  unfold enough
  infer_instance

def result (m : Memory) (a : Args) (status : Nat) (b : Memory) :=
  if enough a then status = Status.OK ∧ HoldsU64 b a.out a.epochs
  else status = Status.BUFFER_TOO_SMALL ∧ SameBytes m b a.out 8

def budget (a : Args) := 96 + 32*a.parts.length + 12*a.sizes.length

def spec : Spec Args where
  name := "lantern_slots_room"
  entry := Entry
  readable := fun _ => Readable
  writable := fun _ => Writable
  state := fun _ _ _ => False
  result := result
  sufficient := fun _ => enough
  secret := fun _ _ _ => False
  callees := []
  stackBound
    | .x86_64, _, _ => 8
    | _, _, _ => 0

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a s b _ h r
  change enough a at h
  change result m a s b at r
  rw [result,ite_eq_left h] at r
  rw [r.1]
  decide

abbrev ControlTrace (machine : Machine Args)
    (executed : machine.Env → machine.Final → List Address → Prop) : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Address), Entry m₁ a → Entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    executed e₁ f₁ pcs₁ → executed e₂ f₂ pcs₂ → pcs₁ = pcs₂

end Lantern.Reference.SlotsRoom
