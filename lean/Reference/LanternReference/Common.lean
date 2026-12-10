import EthLib.Base.Fork
import EthLib.Base.Bytes
import EthLib.Consensus.ConsensusVersion
import LanternModels.Image
import LanternModels.OS

/-!
Shared byte-to-Lean layout definitions, status codes, EthLib fork/preset adapters,
and ISA-independent `Spec` / `Machine` contracts for `lantern`
(`ARCHITECTURE.md` sections 3, 6, and 8).
-/
namespace Lantern.Reference

abbrev Address := BitVec 64
abbrev Memory := Address → BitVec 8

/-- A contiguous caller-authorized byte region `[base, base + bytes)`. -/
structure Region where
  base : Address
  bytes : Nat

def Region.Valid (region : Region) : Prop :=
  region.base.toNat + region.bytes ≤ 2 ^ 64

def Region.Contains (region : Region) (address : Address) : Prop :=
  region.base.toNat ≤ address.toNat ∧ address.toNat < region.base.toNat + region.bytes

def Region.Disjoint (left right : Region) : Prop :=
  ∀ address, ¬(left.Contains address ∧ right.Contains address)

/-- Environment memory grants established at entry. -/
structure Authority where
  readable : Address → Prop
  writable : Address → Prop
  executable : Address → Prop

/-- Natural-number address reduced to 64 bits. -/
abbrev addr (a : Nat) : Address := BitVec.ofNat 64 a

/-- One byte of memory, as the `UInt8` byte type used by `EthLib`. -/
def byteAt (m : Memory) (a : Nat) : UInt8 := ⟨m (addr a)⟩

/-- `n` consecutive bytes from `a` as an `EthLib` `ByteArray`. -/
def bytesAt (m : Memory) (a n : Nat) : ByteArray :=
  ⟨((List.range n).map fun i => byteAt m (a + i)).toArray⟩

/-- An unsigned little-endian number of `w` bytes at `a`. -/
def readLE (m : Memory) (a : Nat) : Nat → Nat
  | 0 => 0
  | w + 1 => (byteAt m a).toNat + 256 * readLE m (a + 1) w

/-- Unsigned 8-, 16-, 32-, and 64-bit little-endian integer reads. -/
def u8At (m : Memory) (a : Nat) : Nat := (byteAt m a).toNat
def u16At (m : Memory) (a : Nat) : Nat := readLE m a 2
def u32At (m : Memory) (a : Nat) : Nat := readLE m a 4
def u64At (m : Memory) (a : Nat) : Nat := readLE m a 8

def region (a n : Nat) : Region := ⟨addr a, n⟩

/-- `[a, a + n)` fits below `2^64` without wrapping. -/
def Fits (a n : Nat) : Prop := a + n ≤ 2 ^ 64

/-- Address `p` lies in `[a, a + n)`. -/
def Within (a n : Nat) (p : Address) : Prop := a ≤ p.toNat ∧ p.toNat < a + n

instance (a n : Nat) (p : Address) : Decidable (Within a n p) := by
  unfold Within; infer_instance

/-- Two natural-number byte intervals share no byte. -/
def Apart (a n b k : Nat) : Prop := a + n ≤ b ∨ b + k ≤ a

/-- Memory agrees with `m` on every byte of `[a, a + n)`. -/
def SameBytes (m m' : Memory) (a n : Nat) : Prop :=
  ∀ i, i < n → m' (addr (a + i)) = m (addr (a + i))

/-- Memory `[a, a + bytes.size)` holds `bytes`. -/
def HoldsBytes (m : Memory) (a : Nat) (bytes : ByteArray) : Prop :=
  ∀ i : Fin bytes.size, byteAt m (a + i.val) = bytes[i]

/-- A u64 at `a` holds `v < 2^64`. -/
def HoldsU64 (m : Memory) (a v : Nat) : Prop := v < 2 ^ 64 ∧ u64At m a = v

def roundUp8 (n : Nat) : Nat := (n + 7) / 8 * 8

def u64Bytes (v : Nat) : ByteArray :=
  ⟨Array.ofFn (n := 8) fun i => UInt8.ofNat (v / 256 ^ i.val)⟩

theorem bytesAt_size (m : Memory) (a n : Nat) : (bytesAt m a n).size = n := by
  simp [bytesAt, ByteArray.size]

/-- Portable `ByteList` / `IndexList` header offsets (`include/lantern.inc`). -/
def listSize (m : Memory) (a : Nat) : Nat := u64At m a
def listOffset (m : Memory) (a : Nat) : Nat := u64At m (a + 8)
def listCount (m : Memory) (a : Nat) : Nat := u64At m (a + 16)

def ByteListHeader (m : Memory) (a : Nat) : Prop :=
  a % 8 = 0 ∧ 24 ≤ listOffset m a ∧ listOffset m a % 8 = 0 ∧
  listOffset m a + listCount m a ≤ listSize m a ∧ Fits a (listSize m a)

def byteListBytes (m : Memory) (a : Nat) : ByteArray :=
  bytesAt m (a + listOffset m a) (listCount m a)

def ScratchBuffer (m : Memory) (a : Nat) : Prop :=
  a % 8 = 0 ∧ 8 ≤ u64At m a ∧ Fits a (u64At m a)

/-! Status codes from `include/lantern.inc` (`ARCHITECTURE.md` section 6). -/
namespace Status

def OK : Nat := 0
def BUFFER_TOO_SMALL : Nat := 1
def INVALID_BLOCK_ROOT_SLOT : Nat := 2
def INVALID_PARTICIPATION_EPOCH : Nat := 3
def INVALID_OVERFLOW : Nat := 4
def INVALID_SHUFFLED_INDEX : Nat := 5
def INVALID_NO_INDICES : Nat := 6
def INVALID_AGGREGATE_PUBKEYS : Nat := 7
def INVALID_BLOCK_SLOT : Nat := 8
def INVALID_BLOCK_OLDER : Nat := 9
def INVALID_PROPOSER_INDEX : Nat := 10
def INVALID_PARENT_ROOT : Nat := 11
def INVALID_PROPOSER_SLASHED : Nat := 12
def INVALID_WITHDRAWALS_LIMIT : Nat := 13
def INVALID_WITHDRAWALS : Nat := 14
def INVALID_PAYLOAD_PARENT_HASH : Nat := 15
def INVALID_PAYLOAD_PREV_RANDAO : Nat := 16
def INVALID_PAYLOAD_TIMESTAMP : Nat := 17
def INVALID_BLOB_COUNT : Nat := 18
def INVALID_PAYLOAD : Nat := 19
def INVALID_RANDAO_REVEAL : Nat := 20
def INVALID_DEPOSITS : Nat := 21
def INVALID_PROPOSER_SLASHING : Nat := 22
def INVALID_ATTESTER_SLASHING : Nat := 23
def INVALID_ATTESTATION : Nat := 24
def INVALID_SOURCE : Nat := 25
def INVALID_VOLUNTARY_EXIT : Nat := 26
def INVALID_BLS_CHANGE : Nat := 27
def INVALID_SYNC_AGGREGATE : Nat := 28
def INVALID_STATE_ROOT : Nat := 29
def INVALID_SLOT : Nat := 30
def INVALID_VALIDATOR_INDEX : Nat := 31
def INVALID_BLOCK_SIGNATURE : Nat := 32
def INVALID_UNKNOWN_BLOCK : Nat := 33
def INVALID_FUTURE_SLOT : Nat := 34
def INVALID_NOT_FINALIZED : Nat := 35
def INVALID_DATA_UNAVAILABLE : Nat := 36
def INVALID_ATTESTATION_TARGET : Nat := 37
def INVALID_ATTESTATION_SLOT : Nat := 38
def INVALID_ANCHOR : Nat := 39
def INVALID_PROPOSER_BOOST : Nat := 40
def NEED_JUSTIFIED_STATE : Nat := 41
def INVALID_CUSTODY_GROUP : Nat := 42
def INVALID_PARENT_PAYLOAD : Nat := 43
def GOSSIP_IGNORE : Nat := 44
def GOSSIP_REJECT : Nat := 45
def INVALID_DEPOSIT : Nat := 46
def INVALID_MERGE_BLOCK : Nat := 47
def INVALID_TOPIC : Nat := 48
def INVALID_PROTOCOL : Nat := 49
def INVALID_CHUNK : Nat := 50
def REQRESP_MORE : Nat := 51
def INVALID_HTTP : Nat := 52
def HTTP_MORE : Nat := 53
def INVALID_JSON : Nat := 54

end Status

/-! ## EthLib Fork & ConsensusVersion Adapters -/

/-- Map a `lantern` build fork to `EthLib.Consensus.ConsensusVersion`. -/
def forkToConsensusVersion : Lantern.Models.Fork → EthLib.Consensus.ConsensusVersion
  | .phase0 => .phase0
  | .altair => .altair
  | .bellatrix => .bellatrix
  | .capella => .capella
  | .deneb => .deneb
  | .electra => .electra
  | .fulu => .fulu
  | .gloas => .gloas

/-- Map a `lantern` build fork to `EthLib.Base.Fork`. -/
def forkToEthLib : Lantern.Models.Fork → EthLib.Base.Fork
  | .phase0 => .phase0
  | .altair => .altair
  | .bellatrix => .bellatrix
  | .capella => .shapella
  | .deneb => .dencun
  | .electra => .pectra
  | .fulu => .fusaka
  | .gloas => .glamsterdam

theorem forkToEthLib_consensusVersion (f : Lantern.Models.Fork) :
    (forkToEthLib f).consensusVersion? = some (forkToConsensusVersion f) := by
  cases f <;> rfl

end Lantern.Reference

namespace Lantern.Contract

open Lantern.Reference Lantern.Models

/-- One modeled call abstracted by an ISA/target proof (`ARCHITECTURE.md` section 8).
Addresses in `reads` and `writes` exclude the call's own stack, code and constants.
`calls` records local and external callees invoked in order; `effects` records declared
OS boundary calls / direct or queued actions; `stack` is the peak stack depth used;
`steps` is the modeled instruction count (counting each abstract OS operation as 1). -/
structure Run where
  status : Nat
  after : Memory
  reads : List Address
  writes : List Address
  calls : List String
  effects : List OS.BoundaryCall := []
  stack : Nat
  steps : Nat

/-- ISA-independent function contract covering all 7 guarantee groups of
`ARCHITECTURE.md` section 8:
1. Reference behaviour (`result`, `sufficient`, `CapacityRulesOutTooSmall`, `unchanged`)
2. State preservation (`state`, `rollback`, `noFailedEffects`)
3. Memory and resource safety (`readable`, `writable`, `resourceFootprint`, `reads`, `writes`)
4. Calls and concurrency (`callees`, `calls`, `Machine.returned`, `PublicTrace`)
5. Termination and bounds (`stackBound`, `steps`, total termination in `Spec.Equal`)
6. Confidentiality (`secret`, `PublicTrace`, non-secret dependence)
7. Effects (`effects`, boundary compliance on success and failure paths)
-/
structure Spec (Args : Type) where
  name : String
  entry : Memory → Args → Prop
  readable : Memory → Args → Address → Prop
  writable : Memory → Args → Address → Prop
  state : Memory → Args → Address → Prop
  resourceFootprint : Memory → Args → Address → Prop := fun _ _ _ => False
  result : Memory → Args → Nat → Memory → Prop
  sufficient : Memory → Args → Prop
  secret : Memory → Args → Address → Prop
  callees : List String
  effects : Memory → Args → Nat → List OS.BoundaryCall → Prop := fun _ _ _ effs => effs = []
  stackBound : Isa → Memory → Args → Nat

/-- One ISA/target's machine view of a call. -/
structure Machine (Args : Type) where
  Env : Type
  Final : Type
  admissible : Env → Memory → Args → Prop
  stack : Env → Address → Prop
  exec : Env → Final → Run → Prop
  returned : Env → Final → Prop
  samePublic : Env → Env → Prop

namespace Spec

variable {Args : Type}

/-- The 7-group guarantee bundle required of every run of `equal`. -/
structure Guarantees (spec : Spec Args) (isa : Isa) (stepBound : Memory → Args → Nat)
    (stack : Address → Prop) (m : Memory) (a : Args) (run : Run) : Prop where
  /-- 1. Reference behaviour: status and post-memory match the reference. -/
  result : spec.result m a run.status run.after
  /-- 3. Memory & resource safety: every write is in the declared write or resource footprint. -/
  writes : ∀ p ∈ run.writes, spec.writable m a p ∨ spec.resourceFootprint m a p
  /-- 3. Memory & resource safety: every read is in readable, writable, or resource footprint. -/
  reads : ∀ p ∈ run.reads, spec.readable m a p ∨ spec.writable m a p ∨ spec.resourceFootprint m a p
  /-- 1. Reference / 3. Memory safety: no byte outside writable, resource footprint, and stack changes. -/
  unchanged : ∀ p, ¬spec.writable m a p → ¬spec.resourceFootprint m a p → ¬stack p → run.after p = m p
  /-- 2. State preservation: non-zero return leaves portable `state` buffers byte-for-byte unchanged. -/
  rollback : run.status ≠ 0 → ∀ p, spec.state m a p → run.after p = m p
  /-- 2. State preservation & 7. Effects: non-zero return introduces no surviving external effect. -/
  noFailedEffects : run.status ≠ 0 → run.effects = []
  /-- 4. Calls: only declared callees are invoked. -/
  calls : ∀ c ∈ run.calls, c ∈ spec.callees
  /-- 5. Termination & bounds: peak stack usage fits the proved ISA stack bound. -/
  stack : run.stack ≤ spec.stackBound isa m a
  /-- 5. Termination & bounds: modeled instruction count fits `stepBound`. -/
  steps : run.steps ≤ stepBound m a
  /-- 7. Effects: emitted direct/OS boundary effects match the contract's causal specification. -/
  effects : spec.effects m a run.status run.effects

/-- The expected `equal` theorem statement (`ARCHITECTURE.md` section 8). -/
def Equal (spec : Spec Args) (isa : Isa) (stepBound : Memory → Args → Nat) (M : Machine Args) : Prop :=
  ∀ e m a, spec.entry m a → M.admissible e m a →
    (∃ f run, M.exec e f run) ∧
    ∀ f run, M.exec e f run → spec.Guarantees isa stepBound (M.stack e) m a run ∧ M.returned e f

/-- `ARCHITECTURE.md` section 8: sufficient capacity rules out `LANTERN_BUFFER_TOO_SMALL`. -/
def CapacityRulesOutTooSmall (spec : Spec Args) : Prop :=
  ∀ m a s m', spec.entry m a → spec.sufficient m a → spec.result m a s m' → s ≠ Status.BUFFER_TOO_SMALL

/-- `ARCHITECTURE.md` section 8 Confidentiality: trace decisions, addresses, callees,
step counts, and boundary effects depend only on public data. -/
def PublicTrace (spec : Spec Args) (M : Machine Args) : Prop :=
  ∀ e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂, spec.entry m₁ a → spec.entry m₂ a →
    M.admissible e₁ m₁ a → M.admissible e₂ m₂ a → M.samePublic e₁ e₂ →
    (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    M.exec e₁ f₁ r₁ → M.exec e₂ f₂ r₂ →
    r₁.reads = r₂.reads ∧ r₁.writes = r₂.writes ∧ r₁.calls = r₂.calls ∧
      r₁.effects = r₂.effects ∧ r₁.steps = r₂.steps

/-- `Equal` instantiated at a fixed memory `m` and arguments `a` (for recursive induction). -/
def EqualAt (spec : Spec Args) (isa : Isa) (stepBound : Memory → Args → Nat)
    (M : Machine Args) (m : Memory) (a : Args) : Prop :=
  ∀ e, M.admissible e m a →
    (∃ f run, M.exec e f run) ∧
    ∀ f run, M.exec e f run → spec.Guarantees isa stepBound (M.stack e) m a run ∧ M.returned e f

theorem equal_iff (spec : Spec Args) (isa : Isa) (stepBound : Memory → Args → Nat)
    (M : Machine Args) :
    spec.Equal isa stepBound M ↔ ∀ m a, spec.entry m a → EqualAt spec isa stepBound M m a :=
  ⟨fun h m a ent e adm => h e m a ent adm, fun h e m a ent adm => h m a ent e adm⟩

/-- Well-founded strong induction over a measure `μ` for recursive or mutually recursive functions. -/
theorem equal_of_induction (spec : Spec Args) (isa : Isa) (stepBound : Memory → Args → Nat)
    (M : Machine Args) (μ : Memory → Args → Nat)
    (step : ∀ m a, spec.entry m a →
      (∀ m' a', μ m' a' < μ m a → spec.entry m' a' → EqualAt spec isa stepBound M m' a') →
      EqualAt spec isa stepBound M m a) :
    spec.Equal isa stepBound M := by
  rw [equal_iff]
  suffices ∀ n m a, μ m a < n → spec.entry m a → EqualAt spec isa stepBound M m a from
    fun m a ent => this _ m a (Nat.lt_succ_self _) ent
  intro n
  induction n with
  | zero => intro m a h; omega
  | succ n ih =>
    intro m a h ent
    exact step m a ent fun m' a' lt ent' => ih m' a' (by omega) ent'

end Spec

/-- Contiguous byte interval `[base, base + n)`. -/
def bytes (base n : Nat) (p : Address) : Prop := Within base n p

end Lantern.Contract
