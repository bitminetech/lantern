import LanternReference.SeenSuperset
import EthLib.Consensus.Gossip.Attestation
import EthLib.Consensus.Gossip.SyncCommittee

namespace Lantern.Reference.SeenAddBits

open Lantern.Models Lantern.Contract
open EthLib.Serialization.Ssz
open SeenKeyRoom (readWord readWord_nat)
open SeenSuperset (decode)

structure Args where
  preset : Preset
  seen : Nat
  extent : Nat
  selector : Nat
  root : Nat
  bits : Nat
  size : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.seen,a.selector,a.root,a.bits]
def span (a : Args) := (a.size+7)/8
def count (m : Memory) (a : Args) := u64At m (a.seen+32)
def table (m : Memory) (a : Args) := a.seen + u64At m (a.seen+24)
def dest (m : Memory) (a : Args) := table m a + count m a*320
def query (m : Memory) (a : Args) (j : Nat) := m (addr (a.bits+j))
def source (a : Args) (j : Nat) :=
  if j = 0 then a.selector else if j < 40 then a.root+(j-8) else a.selector+(j-32)
def payload (m : Memory) (a : Args) (j : Nat) := if j < span a then query m a j else 0

structure Entry (m : Memory) (a : Args) : Prop where
  geom : SeenKeyRoom.SeenGeometry m a.seen a.extent
  selAlign : a.selector % 8 = 0
  rootAlign : a.root % 8 = 0
  bitsAlign : a.bits % 8 = 0
  selFit : Fits a.selector 32
  rootFit : Fits a.root 32
  bitsFit : Fits a.bits (span a)
  sepSel : Apart a.selector 32 a.seen a.extent
  sepRoot : Apart a.root 32 a.seen a.extent
  sepBits : Apart a.bits (span a) a.seen a.extent
  room : dest m a+320 ≤ a.seen+u64At m (a.seen+40)
  limit : a.size ≤ 2048
  sizeEq : u64At m (a.selector+24) = a.size
  padding : ∀ j < span a, ∀ k < 8, a.size ≤ j*8+k → (query m a j).getLsbD k = false

def Readable (a : Args) (p : Address) :=
  Within a.seen a.extent p ∨ Within a.selector 32 p ∨ Within a.root 32 p ∨ Within a.bits (span a) p
def Writable (a : Args) (p : Address) := Within a.seen a.extent p
def Changes (m : Memory) (a : Args) (p : Address) :=
  Within (a.seen+32) 8 p ∨ Within (dest m a) 320 p

structure Record where
  kind : UInt64
  root : EthLib.Consensus.Root
  x : UInt64
  y : UInt64
  size : UInt64
  bits : List Bool
  deriving DecidableEq

/-- Project the eight little-endian header words and the SSZ payload. -/
def record (word : Nat → UInt64) (bits : Nat → BitVec 8) : Record :=
  ⟨word 0, Vector.ofFn (fun i => UInt8.ofNat
    ((word (8 + i.val/8*8)).toNat >>> (8 * (i.val%8)))), word 40, word 48,
    word 56, decode bits (word 56).toNat⟩

def ref (m : Memory) (a : Args) :=
  record (fun j => readWord m (source a j)) (query m a)

def atRow (m : Memory) (p : Nat) :=
  record (fun j => readWord m (p+j)) (fun i => m (addr (p+64+i)))

def result (m : Memory) (a : Args) (status : Nat) (f : Memory) :=
  status = Status.OK ∧ HoldsU64 f (a.seen+32) (count m a+1) ∧
  atRow f (dest m a) = ref m a ∧
  (∀ j < 256, f (addr (dest m a+64+j)) = payload m a j) ∧
  ∀ p, ¬Changes m a p → f p = m p

def Post (m : Memory) (a : Args) (status : Nat) (f : Memory) :=
  result m a status f ∧ ∀ p, ¬Writable a p → f p = m p

def spec : Spec Args where
  name := "lantern_seen_add_bits"
  entry := Entry
  readable := fun _ => Readable
  writable := fun _ => Writable
  state := fun _ => Writable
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
  change result m a status m' at h
  rw [h.1]
  decide

abbrev ControlTrace (machine : Machine Args)
    (executed : machine.Env → machine.Final → List Address → Prop) : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Address), Entry m₁ a → Entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    executed e₁ f₁ pcs₁ → executed e₂ f₂ pcs₂ → pcs₁ = pcs₂

variable {m f : Memory} {a : Args} {i j : Nat}


/-- The bit-record projection of the aggregate operation. The numeric aggregator
key is inserted separately by the gossip caller. -/
theorem aggregate {preset fork} (s : EthLib.Consensus.Seen)
    (signed : EthLib.Consensus.SignedAggregateAndProof preset fork)
    (root : EthLib.Consensus.Root) {status} (h : result m a status f)
    (kind : (ref m a).kind = 1) (hr : (ref m a).root = root)
    (hc : (ref m a).x = EthLib.Consensus.aggregateKeyCommittee signed.message.aggregate)
    (hb : (ref m a).bits = signed.message.aggregate.aggregationBits.bits.toList) :
    (atRow f (dest m a)).kind = 1 ∧
    (s.recordAggregateAndProof signed root).aggregateBits =
      (((atRow f (dest m a)).root,(atRow f (dest m a)).x),
        (atRow f (dest m a)).bits) :: s.aggregateBits := by
  rw [h.2.2.1,hr,hc,hb]
  exact ⟨kind,rfl⟩

theorem contribution {preset} (s : EthLib.Consensus.Seen)
    (signed : EthLib.Consensus.SignedContributionAndProof preset) {status}
    (h : result m a status f)
    (kind : (ref m a).kind = 2)
    (hr : (ref m a).root = signed.message.contribution.beaconBlockRoot)
    (hs : (ref m a).x = signed.message.contribution.slot)
    (hc : (ref m a).y = signed.message.contribution.subcommitteeIndex)
    (hb : (ref m a).bits = signed.message.contribution.aggregationBits.bits.toList) :
    (atRow f (dest m a)).kind = 2 ∧
    (s.recordContributionAndProof signed).syncContributionBits =
      (((atRow f (dest m a)).x,(atRow f (dest m a)).root,(atRow f (dest m a)).y),
        (atRow f (dest m a)).bits) :: s.syncContributionBits := by
  rw [h.2.2.1,hr,hs,hc,hb]
  exact ⟨kind,rfl⟩

end Lantern.Reference.SeenAddBits
