import LanternReference.GenesisSize

namespace Lantern.Reference.StateCopySize

open Lantern.Models Lantern.Contract
open GenesisSize (ethPreset)

structure Row where
  field : Nat
  stride : Nat
  room : Nat
  width : Nat
  minimum : Nat
  deriving DecidableEq, Repr

/-- Fixed prefix lengths of the portable BeaconState layout. -/
def fixed : Preset → Fork → Nat
  | .mainnet, .phase0 => 2687464
  | .mainnet, .altair => 2736728
  | .mainnet, .bellatrix => 2736744
  | .mainnet, .capella => 2736776
  | .mainnet, .deneb => 2736776
  | .mainnet, .electra => 2736872
  | .mainnet, .fulu => 2737384
  | .mainnet, .gloas => 3135296
  | .minimal, .phase0 => 7144
  | .minimal, .altair => 10328
  | .minimal, .bellatrix => 10344
  | .minimal, .capella => 10376
  | .minimal, .deneb => 10376
  | .minimal, .electra => 10472
  | .minimal, .fulu => 10600
  | .minimal, .gloas => 14664

def listRow (field stride room : Nat) : Row := ⟨field,stride,room,stride,0⟩
def single (field capacity : Nat) : Row := ⟨field,0,0,0,capacity⟩

/-- The field order and StateRoom offsets come from the portable layout.
The nested capacities use the same ETHLIB preset as the state. -/
def rows (p : Preset) (f : Fork) : List Row :=
  let config := ethPreset p
  let first := 184 + 64 * config.SLOTS_PER_HISTORICAL_ROOT.toNat
  let phase := GenesisSize.fixedBytes p
  let afterSync := if p = .minimal then 10328 else 2736728
  let initial := [listRow first 32 48,listRow (first+88) 72 8,
    listRow (first+112) 128 0,listRow (first+128) 8 0]
  let nested := GenesisSize.pendingAttestationStride p
  let sync := initial ++ [listRow (phase-160) 1 0,listRow (phase-144) 1 0,listRow phase 8 0]
  let header := single afterSync ((if f = .bellatrix then 560 else if f = .capella then 592 else 608) +
    config.MAX_EXTRA_DATA_BYTES.toNat)
  let summaries := listRow (afterSync+32) 64 16
  let pending := fun n => [listRow n 192 24,listRow (n+16) 24 32,listRow (n+32) 16 40]
  match f with
  | .phase0 => initial ++ [⟨phase-160,0,56,nested,0⟩,⟨phase-144,0,56,nested,0⟩]
  | .altair => sync
  | .bellatrix => sync ++ [header]
  | .capella | .deneb => sync ++ [header,summaries]
  | .electra | .fulu => sync ++ [header,summaries] ++ pending (afterSync+96)
  | .gloas =>
    let builders := fixed p .fulu + 16
    -- Skip the builder cursor, execution availability bits and two epochs of payments.
    let withdrawals := builders + 24 + config.SLOTS_PER_HISTORICAL_ROOT.toNat / 8 +
      2 * config.SLOTS_PER_EPOCH.toNat * 56
    sync ++ [listRow (afterSync+48) 64 16] ++ pending (afterSync+112) ++
      [listRow builders 96 64, listRow withdrawals 40 72,
       single (withdrawals+16) (248 + 48 * config.MAX_BLOB_COMMITMENTS_PER_BLOCK.toNat),
       ⟨withdrawals+32,48,0,0,48 * config.MAX_WITHDRAWALS_PER_PAYLOAD.toNat⟩]

/-- A public view of the PartRef and the nested entry sizes, where present. -/
structure Part where
  row : Row
  offset : Nat
  count : Nat
  sizes : List Nat
  extra : Nat
  deriving Repr

def Part.used (p : Part) :=
  if p.row.stride = 0 then p.sizes.sum else p.count * p.row.stride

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

def argsList (a : Args) := [a.state,a.room,a.size]
def Args.fixed (a : Args) := StateCopySize.fixed a.preset a.fork
def Args.need (a : Args) := required a.fixed a.parts

def tableBytes (ps : List Part) := 16 + 48 * ps.length

def Row.limit (r : Row) := (2^64 - 1) / max 1 r.width

structure Row.Loaded (r : Row) (m : Memory) (t : Nat) : Prop where
  field : u64At m t = r.field
  stride : u64At m (t+8) = r.stride
  room : u64At m (t+16) = r.room
  width : u64At m (t+24) = r.width
  minimum : u64At m (t+32) = r.minimum
  limit : u64At m (t+40) = r.limit

def Headers (m : Memory) (q : Nat) : List Nat → Prop
  | [] => True
  | n::ns => 8 ≤ n ∧ n%8 = 0 ∧ u64At m q = n ∧ Headers m (q+n) ns

structure Part.Valid (p : Part) (m : Memory) (a : Args) : Prop where
  nonzero : p.row.field ≠ 0
  fieldAligned : p.row.field%8 = 0
  fieldFit : p.row.field+16 ≤ a.fixed
  roomFit : p.row.room+8 ≤ 80
  roomAligned : p.row.room%8 = 0
  offsetEq : u64At m (a.state+p.row.field) = p.offset
  countEq : u64At m (a.state+p.row.field+8) = p.count
  extraEq : u64At m (a.room+p.row.room) = p.extra
  aligned : p.offset%8 = 0
  nested : p.row.stride = 0 → p.sizes.length = p.count ∧ Headers m (a.state+p.offset) p.sizes
  flat : p.row.stride ≠ 0 → p.sizes = []
  singleCount : p.row.stride = 0 → p.row.width = 0 → p.count ≤ 1
  covers : p.offset+p.used ≤ a.extent

def Layout (m : Memory) (a : Args) (t beginAt : Nat) : List Part → Prop
  | [] => u64At m t = 0
  | p::ps => p.row.Loaded m t ∧ p.Valid m a ∧ beginAt ≤ p.offset ∧
    Layout m a (t+48) (p.offset+p.used) ps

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
  prefixFits : a.fixed ≤ a.extent
  apartState : Apart a.size 8 a.state a.extent
  apartRoom : Apart a.size 8 a.room 80
  apartTable : Apart a.size 8 a.table (tableBytes a.parts)
  fields : a.parts.map Part.row = rows a.preset a.fork
  fixedEq : u64At m a.table = a.fixed
  layout : Layout m a (a.table+8) a.fixed a.parts

def Readable (a : Args) (q : Address) :=
  Within a.state a.extent q ∨ Within a.room 80 q ∨ Within a.table (tableBytes a.parts) q

def Writable (a : Args) := Within a.size 8

def result (m : Memory) (a : Args) (status : Nat) (b : Memory) :=
  if a.need < 2^64 then status = Status.OK ∧ HoldsU64 b a.size a.need
  else status = Status.INVALID_OVERFLOW ∧ SameBytes m b a.size 8

def cost : List Part → Nat
  | [] => 16
  | p::ps => 64 + 10*p.sizes.length + cost ps

def budget (a : Args) := 16 + cost a.parts

def spec : Spec Args where
  name := "lantern_beacon_state_copy_size"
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

end Lantern.Reference.StateCopySize
