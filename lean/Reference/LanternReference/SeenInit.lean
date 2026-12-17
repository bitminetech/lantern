import LanternReference.SeenSize
import LanternReference.EpochReset
import LanternReference.AppendPendingDeposit

namespace Lantern.Reference.SeenInit

open Lantern.Models Lantern.Contract
export EpochReset (Write)
export AppendPendingDeposit (readCongr)

structure Args where
  preset : Preset
  room : Nat
  seen : Nat
  extent : Nat
  keys : Nat
  bits : Nat
  blocks : Nat
  headers : Nat
  roots : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.room,a.seen]

structure Entry (m : Memory) (a : Args) : Prop where
  roomFit : Fits a.room 40
  seenFit : Fits a.seen a.extent
  roomAligned : a.room % 8 = 0
  seenAligned : a.seen % 8 = 0
  roomApart : Apart a.seen a.extent a.room 40
  header : 8 ≤ a.extent
  sizeEq : u64At m a.seen = a.extent
  keysEq : u64At m a.room = a.keys
  bitsEq : u64At m (a.room+8) = a.bits
  blocksEq : u64At m (a.room+16) = a.blocks
  headersEq : u64At m (a.room+24) = a.headers
  rootsEq : u64At m (a.room+32) = a.roots

def Readable (a : Args) (q : Address) := Within a.room 40 q ∨ Within a.seen 8 q
def Writable (a : Args) (q : Address) := Within a.seen a.extent q

def need (a : Args) := SeenSize.exactSize a.keys a.bits a.blocks a.headers a.roots
def valid (a : Args) := SeenSize.accepts a.keys a.bits a.blocks a.headers a.roots
instance (a : Args) : Decidable (valid a) :=
  inferInstanceAs (Decidable (SeenSize.accepts a.keys a.bits a.blocks a.headers a.roots))

def checked (a : Args) := SeenSize.checkedSize
  ⟨UInt64.ofNat a.keys,UInt64.ofNat a.bits,UInt64.ofNat a.blocks,
    UInt64.ofNat a.headers,UInt64.ofNat a.roots⟩

/-- An unrepresentable capacity cannot fit a caller-supplied u64 extent. -/
def outcome (a : Args) : Nat :=
  match checked a with
  | .error _ => Status.BUFFER_TOO_SMALL
  | .ok n => if a.extent < n.toNat then Status.BUFFER_TOO_SMALL else Status.OK

def keysAt (a : Args) := 112 + SeenSize.indexBytes a.keys
def bitsAt (a : Args) := keysAt a + a.keys*32
def blocksAt (a : Args) := bitsAt a + a.bits*320
def rootsAt (a : Args) := blocksAt a + a.blocks*48
def headersAt (a : Args) := rootsAt a + a.roots*128

def headerWord (a : Args) : Nat → Nat
  | 0 => a.extent
  | 8 => keysAt a
  | 24 => bitsAt a
  | 40 => blocksAt a
  | 56 => headersAt a
  | 80 => 112
  | 88 => SeenSize.indexSlots a.keys
  | 96 => rootsAt a
  | _ => 0

def Header (a : Args) (f : Memory) :=
  ∀ j, j%8 = 0 → j+8 ≤ 112 → HoldsU64 f (a.seen+j) (headerWord a j)

def wellFormed (a : Args) : Prop :=
  a.keys < 2^31 ∧ 2*a.keys ≤ SeenSize.indexSlots a.keys ∧ 0 < SeenSize.indexSlots a.keys ∧
  112 + SeenSize.indexSlots a.keys * 4 ≤ keysAt a ∧ keysAt a % 8 = 0 ∧
  keysAt a + 32*a.keys = bitsAt a ∧ bitsAt a % 8 = 0 ∧
  bitsAt a + 320*a.bits = blocksAt a ∧ blocksAt a % 8 = 0 ∧
  blocksAt a + 48*a.blocks = rootsAt a ∧ rootsAt a % 8 = 0 ∧
  rootsAt a + 128*a.roots = headersAt a ∧ headersAt a % 8 = 0 ∧
  headersAt a + a.headers ≤ a.extent

/-- Empty representation only. No decoding assumption on pre-call output bytes. -/
def representsEmpty (a : Args) (f : Memory) (s : EthLib.Consensus.Seen) : Prop :=
  Header a f ∧ (∀ q, Within (a.seen+112) (a.extent-112) q → f q = 0) ∧
    s.voluntaryExitIndices = ∅ ∧
    s.proposerSlashingIndices = ∅ ∧
    s.attesterSlashingIndices = ∅ ∧
    s.blsToExecutionChangeIndices = ∅ ∧
    s.syncMessageKeys = [] ∧
    s.syncContributionAggregatorKeys = [] ∧
    s.syncContributionBits = [] ∧
    s.proposerSlots = [] ∧
    s.attestationValidatorEpochs = [] ∧
    s.aggregatorEpochs = [] ∧
    s.aggregateBits = [] ∧
    s.blobSidecarTuples = [] ∧
    s.dataColumnSidecarTuples = [] ∧
    s.dataColumnSidecarRoots = [] ∧
    s.proposerPreferences = [] ∧
    s.executionPayloadEnvelopes = [] ∧
    s.executionPayloadGasLimits = [] ∧
    s.payloadAttestationValidators = [] ∧
    s.executionPayloadBids = [] ∧
    s.bestExecutionPayloadBids = [] ∧
    s.inclusionListKeys = []

def result (m : Memory) (a : Args) (status : Nat) (f : Memory) : Prop :=
  status = outcome a ∧
  if status = 0 then wellFormed a ∧ representsEmpty a f {} else f = m

def Post (m : Memory) (a : Args) (status : Nat) (f : Memory) :=
  result m a status f ∧ ∀ q, ¬Writable a q → f q = m q

def spec : Spec Args where
  name := "lantern_seen_init"
  entry := Entry
  readable := fun _ a => Readable a
  writable := fun _ a => Writable a
  state := fun _ _ _ => False
  resourceFootprint := fun _ _ _ => False
  result := result
  sufficient := fun _ a => valid a ∧ need a ≤ a.extent
  secret := fun _ _ _ => False
  callees := []
  effects := fun _ _ _ es => es = []
  stackBound
    | .x86_64, _, _ => 8
    | _, _, _ => 0

variable {m : Memory} {a : Args}

theorem Entry.bounds (he : Entry m a) :
    a.seen+a.extent ≤ 2^64 ∧ a.room+40 ≤ 2^64 ∧ 8 ≤ a.extent ∧ a.extent < 2^64 ∧
    a.keys < 2^64 ∧ a.bits < 2^64 ∧ a.blocks < 2^64 ∧ a.headers < 2^64 ∧ a.roots < 2^64 := by
  refine ⟨he.seenFit,he.roomFit,he.header,?_,?_,?_,?_,?_,?_⟩
  · rw [← he.sizeEq]; exact SeenSize.u64At_lt _ _
  · rw [← he.keysEq]; exact SeenSize.u64At_lt _ _
  · rw [← he.bitsEq]; exact SeenSize.u64At_lt _ _
  · rw [← he.blocksEq]; exact SeenSize.u64At_lt _ _
  · rw [← he.headersEq]; exact SeenSize.u64At_lt _ _
  · rw [← he.rootsEq]; exact SeenSize.u64At_lt _ _

theorem Entry.status (he : Entry m a) :
    outcome a = if valid a then (if a.extent < need a then 1 else 0) else 1 := by
  have hb := he.bounds
  unfold outcome checked
  rw [SeenSize.checkedSize_eq]
  simp only [UInt64.toNat_ofNat',Nat.mod_eq_of_lt (by omega : a.keys < 2^64),
    Nat.mod_eq_of_lt (by omega : a.bits < 2^64),Nat.mod_eq_of_lt (by omega : a.blocks < 2^64),
    Nat.mod_eq_of_lt (by omega : a.headers < 2^64),Nat.mod_eq_of_lt (by omega : a.roots < 2^64)]
  by_cases h : SeenSize.accepts a.keys a.bits a.blocks a.headers a.roots
  · rw [ite_eq_left h,ite_eq_left (show valid a from h)]
    simp only [UInt64.toNat_ofNat',Nat.mod_eq_of_lt h.2]
    rfl
  · rw [ite_eq_right h,ite_eq_right (show ¬valid a from h)];rfl

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a s f he enough h
  have eq : s = outcome a := h.1
  rw [eq,Entry.status he,ite_eq_left enough.1,ite_eq_right (Nat.not_lt.mpr enough.2)]
  decide

abbrev ControlTrace (machine : Machine Args)
    (executed : machine.Env → machine.Final → List Address → Prop) : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Address), Entry m₁ a → Entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    executed e₁ f₁ pcs₁ → executed e₂ f₂ pcs₂ → pcs₁ = pcs₂

end Lantern.Reference.SeenInit
