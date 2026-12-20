import LanternReference.SlotsRoom
import LanternReference.ParentRoom
import LanternReference.RequestsRoom

namespace Lantern.Reference.BlockRoom

open Lantern.Models Lantern.Contract
open GenesisSize (ethPreset)

structure Counts where
  deposits : Nat
  attestations : Nat
  requests : Nat
  withdrawals : Nat
  consolidations : Nat
  builders : Nat

def Counts.forBlock {p : EthLib.Consensus.Preset} {f : EthLib.Base.Fork}
    (q : EthLib.Consensus.ExecutionRequests p f) (deposits attestations : Nat) : Counts :=
  let g := RequestsRoom.fromRequests q deposits
  ⟨g.extra,attestations,g.deposits,g.withdrawals,g.consolidations,0⟩

def Counts.forParent {p : EthLib.Consensus.Preset}
    (q : EthLib.Consensus.ExecutionRequests p .glamsterdam) (attestations : Nat) : Counts :=
  let g := ParentRoom.fromRequests q
  ⟨0,attestations,g.deposits,g.withdrawals,g.consolidations,g.builders⟩

/-- Only the public lengths, offsets and size headers enter the capacity calculation.
The two extents are supplied by the caller independently of those headers. -/
structure Args where
  preset : Preset
  fork : Fork
  state : Nat
  extent : Nat
  body : Nat
  length : Nat
  table : Nat
  first : Nat → Nat
  count : Nat → Nat
  prior : List Nat
  current : List Nat
  growth : Counts
  requestOffset : Nat
  bidOffset : Nat
  messageOffset : Nat
  bidSize : Nat

def argsList (a : Args) := [a.state,a.body]

def Args.legacy (a : Args) := a.fork != .fulu && a.fork != .gloas
def Args.execution (a : Args) := SlotsRoom.deposits a.fork
def Args.extra (a : Args) := if a.legacy then a.growth.deposits else 0
def Args.pending (a : Args) := a.extra + a.growth.requests + a.growth.consolidations
def Args.attBytes (a : Args) := a.growth.attestations * GenesisSize.pendingAttestationStride a.preset
def Args.withdrawBytes (a : Args) := (ethPreset a.preset).MAX_WITHDRAWALS_PER_PAYLOAD.toNat * 48

/-- Each pair of adjacent indices denotes two consecutive state parts.
The end of a final part is the independent size of the state. -/
def Args.space (a : Args) (i : Nat) := a.first (i+8) - a.first i
def Args.room (a : Args) (i width reserve : Nat) :=
  (a.count i + reserve) * width ≤ a.space i

def validators (a : Args) :=
  a.room 8 128 a.extra ∧ a.room 16 8 a.extra ∧
    (if a.fork = .phase0 then
       a.prior.sum + a.attBytes ≤ a.space 24 ∧ a.current.sum + a.attBytes ≤ a.extent-a.first 32
     else a.room 24 1 a.extra ∧ a.room 32 1 a.extra ∧ a.room 40 8 a.extra)

def requests (a : Args) :=
  a.room 64 192 a.pending ∧ a.room 72 24 a.growth.withdrawals ∧ a.room 80 16 a.growth.consolidations

def parent (a : Args) :=
  a.room 88 96 a.growth.builders ∧ a.room 96 40 1 ∧ a.bidSize ≤ a.space 104 ∧
  a.withdrawBytes ≤ a.extent-a.first 112

def enough (a : Args) :=
  a.room 0 72 1 ∧ (a.legacy → validators a) ∧ (a.execution → requests a) ∧
    (a.fork = .gloas → parent a)

instance (a : Args) : Decidable (enough a) := by
  unfold enough validators requests parent Args.room
  split <;> infer_instance

def status (a : Args) := if enough a then Status.OK else Status.BUFFER_TOO_SMALL

/-- The execution reservations agree with the checked query helper for
every ETHLIB request object. Fulu supplies zero extra Eth1 deposits. -/
theorem executionGrowth (a : Args) {p : EthLib.Consensus.Preset} {f : EthLib.Base.Fork}
    (q : EthLib.Consensus.ExecutionRequests p f) (d att : Nat)
    (h : a.growth = Counts.forBlock q d att) :
    [a.pending,a.growth.withdrawals,a.growth.consolidations,1] =
      RequestsRoom.reservations (RequestsRoom.fromRequests q a.extra) := by
  simp [Args.pending,h,Counts.forBlock,RequestsRoom.reservations,RequestsRoom.fromRequests,
    Nat.add_assoc,Nat.add_comm]

theorem parentGrowth (a : Args) {p : EthLib.Consensus.Preset}
    (q : EthLib.Consensus.ExecutionRequests p .glamsterdam) (att : Nat)
    (h : a.growth = Counts.forParent q att) :
    [a.pending,a.growth.withdrawals,a.growth.consolidations,a.growth.builders,1] =
      ParentRoom.reservations (ParentRoom.fromRequests q) := by
  simp [Args.pending,Args.extra,h,Counts.forParent,ParentRoom.reservations,ParentRoom.fromRequests]

/-- Positions in the read-only layout descriptor. The offsets come from the same
portable BeaconState and block-body layouts used by the state copy operation. -/
def Args.field (a : Args) (i : Nat) : Nat :=
  let reg := SlotsRoom.registry a.preset
  let phase := StateCopySize.fixed a.preset .phase0
  let sync := StateCopySize.fixed a.preset .altair
  let fulu := StateCopySize.fixed a.preset .fulu
  let cfg := ethPreset a.preset
  let payments := fulu + 40 + cfg.SLOTS_PER_HISTORICAL_ROOT.toNat/8 + 112*cfg.SLOTS_PER_EPOCH.toNat
  let q := sync + if a.fork = .gloas then 112 else 96
  match i with
  | 0 => reg-24
  | 8 => reg
  | 16 => if a.legacy then reg+16 else 0
  | 24 => if a.legacy then phase-160 else 0
  | 32 => if a.legacy then phase-144 else 0
  | 40 => if a.legacy && a.fork != .phase0 then phase else 0
  | 48 => if a.legacy && a.fork != .phase0 && a.fork != .altair then sync else 0
  | 56 => if a.execution then (if a.preset = .mainnet then 496 else 440) else 0
  | 64 => if a.execution then q else 0
  | 72 => if a.execution then q+16 else 0
  | 80 => if a.execution then q+32 else 0
  | 88 => if a.fork = .gloas then fulu+16 else 0
  | 96 => if a.fork = .gloas then payments else 0
  | 104 => if a.fork = .gloas then payments+16 else 0
  | 112 => if a.fork = .gloas then payments+32 else 0
  | 120 => if a.fork = .gloas then (if a.preset = .mainnet then 464 else 408) else 0
  | 128 => if a.fork = .gloas then a.withdrawBytes else 0
  | _ => 0

def Args.slot (a : Args) (i : Nat) := a.state + a.field i
def Args.query (a : Args) := a.body+a.requestOffset
def Args.signed (a : Args) := a.body+a.bidOffset
def Args.message (a : Args) := a.signed+a.messageOffset

structure Header (m : Memory) (a : Args) (i : Nat) : Prop where
  aligned : a.field i % 8 = 0
  fit : a.field i + 8 ≤ a.extent
  value : u64At m (a.slot i) = a.first i
  inside : a.first i ≤ a.extent

structure Part (m : Memory) (a : Args) (i width : Nat) : Prop where
  start : Header m a i
  stop : Header m a (i+8)
  fits : a.field i + 16 ≤ a.extent
  count : u64At m (a.slot i+8) = a.count i
  live : a.first i + a.count i * width ≤ a.first (i+8)

structure Pending (m : Memory) (a : Args) (i last : Nat) (ns : List Nat) : Prop where
  start : Header m a i
  fits : a.field i + 16 ≤ a.extent
  count : u64At m (a.slot i+8) = ns.length
  aligned : a.first i % 8 = 0
  live : a.first i + ns.sum ≤ last
  bound : last ≤ a.extent
  shape : SlotsRoom.Nested m (a.state + a.first i) ns

structure Registry (m : Memory) (a : Args) : Prop where
  deposits : u64At m (a.body+264) = a.growth.deposits
  limit : a.growth.deposits ≤ (ethPreset a.preset).MAX_DEPOSITS.toNat
  validators : Part m a 8 128
  balances : Part m a 16 8
  size : ∀ i ∈ [8,16,24,32,40], (i ≤ 16 ∨ a.fork ≠ .phase0) →
    a.count i ≤ (ethPreset a.preset).VALIDATOR_REGISTRY_LIMIT.toNat
  attestations : a.fork = .phase0 → u64At m (a.body+248) = a.growth.attestations
  attLimit : a.fork = .phase0 → a.growth.attestations ≤ (ethPreset a.preset).MAX_ATTESTATIONS.toNat
  prior : a.fork = .phase0 → Pending m a 24 (a.first 32) a.prior
  current : a.fork = .phase0 → Pending m a 32 a.extent a.current
  previousFlags : a.fork ≠ .phase0 → Part m a 24 1
  currentFlags : a.fork ≠ .phase0 → Part m a 32 1
  inactivity : a.fork ≠ .phase0 → Part m a 40 8

structure Execution (m : Memory) (a : Args) : Prop where
  field : a.field 56 + 8 ≤ a.length
  aligned : a.field 56 % 8 = 0
  offset : u64At m (a.body+a.field 56) = a.requestOffset
  alignment : a.requestOffset % 8 = 0
  fit : a.requestOffset + 56 ≤ a.length
  dep : u64At m (a.query+16) = a.growth.requests
  withdraw : u64At m (a.query+32) = a.growth.withdrawals
  cons : u64At m (a.query+48) = a.growth.consolidations
  deposits : Part m a 64 192
  withdrawals : Part m a 72 24
  consolidations : Part m a 80 16
  sizes : a.pending < 2^58 ∧ a.growth.withdrawals < 2^58

structure Parent (m : Memory) (a : Args) : Prop where
  fit : a.requestOffset + 72 ≤ a.length
  buildersEq : u64At m (a.query+64) = a.growth.builders
  bound : a.growth.builders < 2^58
  builders : Part m a 88 96
  payments : Part m a 96 40
  last : Header m a 112
  ordered : a.first 104 ≤ a.first 112
  field : a.field 120 + 8 ≤ a.length
  aligned : a.field 120 % 8 = 0
  offset : u64At m (a.body+a.field 120) = a.bidOffset
  signedFit : a.bidOffset + 16 ≤ a.length
  signedAligned : a.bidOffset % 8 = 0
  message : u64At m (a.signed+8) = a.messageOffset
  messageFit : a.bidOffset + a.messageOffset + 8 ≤ a.length
  messageAligned : a.messageOffset % 8 = 0
  size : u64At m a.message = a.bidSize

structure Entry (m : Memory) (a : Args) : Prop where
  stateFit : Fits a.state a.extent
  bodyFit : Fits a.body a.length
  tableFit : Fits a.table 136
  stateAligned : a.state%8 = 0
  bodyAligned : a.body%8 = 0
  tableAligned : a.table%8 = 0
  stateSize : u64At m a.state = a.extent
  bodySize : u64At m a.body = a.length
  stateHeader : 8 ≤ a.extent
  bodyHeader : 272 ≤ a.length
  layout : ∀ i, i%8 = 0 → i ≤ 128 → u64At m (a.table+i) = a.field i
  vote : Part m a 0 72
  registry : a.legacy → Registry m a
  execution : a.execution → Execution m a
  parent : a.fork = .gloas → Parent m a

def Readable (a : Args) (q : Address) :=
  Within a.state a.extent q ∨ Within a.body a.length q ∨ Within a.table 136 q

def Writable (_ : Args) (_ : Address) : Prop := False

def result (m : Memory) (a : Args) (s : Nat) (b : Memory) := s = status a ∧ b = m

def budget (a : Args) := 256 + 12*(a.prior.length + a.current.length)

def spec : Spec Args where
  name := "lantern_block_room"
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
  rw [r.1,status,ite_eq_left h]
  decide

abbrev ControlTrace (machine : Machine Args)
    (executed : machine.Env → machine.Final → List Address → Prop) : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Address), Entry m₁ a → Entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    executed e₁ f₁ pcs₁ → executed e₂ f₂ pcs₂ → pcs₁ = pcs₂

end Lantern.Reference.BlockRoom
