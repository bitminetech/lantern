import EthLib.Base.Uint64
import EthLib.Consensus.Transition.Genesis
import LanternReference.Common

/-! Portable Phase 0 genesis sizing uses the pinned consensus types and limits.
The sizing operation and the StateRoom layout are Lantern interfaces. -/

namespace Lantern.Reference.GenesisSize

open EthLib.Base Lantern.Models Lantern.Contract

set_option maxHeartbeats 2000000

structure Args where
  preset : Preset
  depositCount : Nat
  room : Nat
  size : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) : List Nat := [a.depositCount, a.room, a.size]

/-- The complete 80-byte input. A Phase 0 constructor uses four fields. -/
structure StateRoom where
  validators : UInt64
  eth1DataVotes : UInt64
  historicalSummaries : UInt64
  pendingDeposits : UInt64
  pendingPartialWithdrawals : UInt64
  pendingConsolidations : UInt64
  historicalRoots : UInt64
  pendingAttestations : UInt64
  builders : UInt64
  builderPendingWithdrawals : UInt64
  deriving DecidableEq, Repr

def readRoom (m : Memory) (p : Nat) : StateRoom :=
  ⟨UInt64.ofNat (u64At m p), UInt64.ofNat (u64At m (p + 8)),
   UInt64.ofNat (u64At m (p + 16)), UInt64.ofNat (u64At m (p + 24)),
   UInt64.ofNat (u64At m (p + 32)), UInt64.ofNat (u64At m (p + 40)),
   UInt64.ofNat (u64At m (p + 48)), UInt64.ofNat (u64At m (p + 56)),
   UInt64.ofNat (u64At m (p + 64)), UInt64.ofNat (u64At m (p + 72))⟩

def ethPreset : Preset → EthLib.Consensus.Preset
  | .mainnet => .mainnet
  | .minimal => .minimal

abbrev Phase0State (p : Preset) := EthLib.Consensus.BeaconState (ethPreset p) .phase0

abbrev rootStride : Nat := 32
abbrev eth1VoteStride : Nat := 32 + 8 + 32
abbrev validatorStride : Nat := 48 + 32 + 8 + 8 + 4 * 8
abbrev balanceStride : Nat := 8
abbrev checkpointBytes : Nat := 8 + rootStride
abbrev attestationDataBytes : Nat := 8 + 8 + rootStride + 2 * checkpointBytes
abbrev pendingAttestationFixedBytes : Nat := 8 + 16 + attestationDataBytes + 8 + 8

def pendingAttestationStride (p : Preset) : Nat :=
  roundUp8 (pendingAttestationFixedBytes + ((ethPreset p).MAX_VALIDATORS_PER_COMMITTEE.toNat + 7) / 8)

/-- Fixed portable BeaconState fields in their Phase 0 order, including six PartRefs. -/
def fixedBytes (p : Preset) : Nat :=
  let ep := ethPreset p
  8 + 8 + rootStride + 8 + 16 + 112 +
  2 * rootStride * ep.SLOTS_PER_HISTORICAL_ROOT.toNat + 16 +
  eth1VoteStride + 16 + 8 + 16 + 16 +
  rootStride * ep.EPOCHS_PER_HISTORICAL_VECTOR.toNat +
  8 * ep.EPOCHS_PER_SLASHINGS_VECTOR.toNat +
  16 + 16 + 8 + 3 * checkpointBytes

theorem fixedBytes_minimal : fixedBytes .minimal = 7144 := by decide
theorem fixedBytes_mainnet : fixedBytes .mainnet = 2687464 := by decide
theorem fixedBytes_lt (p : Preset) : fixedBytes p < 2 ^ 64 := by cases p <;> decide
theorem pendingAttestationStride_eq (p : Preset) : pendingAttestationStride p = 424 := by
  cases p <;> decide

/-- Full protocol maxima are used for the sufficient-sizing corollary.
The callable operation also accepts room beyond these maxima. -/
def protocolInputBound (p : Preset) (n v e h t : Nat) : Prop :=
  let ep := ethPreset p
  n ≤ EthLib.Consensus.DEPOSIT_CONTRACT_LIMIT ∧
  v ≤ ep.VALIDATOR_REGISTRY_LIMIT.toNat ∧
  e ≤ ep.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat * ep.SLOTS_PER_EPOCH.toNat ∧
  h ≤ ep.HISTORICAL_ROOTS_LIMIT.toNat ∧
  t ≤ ep.MAX_ATTESTATIONS.toNat * ep.SLOTS_PER_EPOCH.toNat

def exactSize (p : Preset) (n validators votes roots attestations : Nat) : Nat :=
  fixedBytes p + (n + validators) * (validatorStride + balanceStride) +
  votes * eth1VoteStride + roots * rootStride + attestations * (2 * pendingAttestationStride p)

/-- Layout construction uses six independent, rounded capacities, in BeaconState field order. -/
def partsSize (p : Preset) (n validators votes roots attestations : Nat) : Nat :=
  fixedBytes p + roundUp8 (roots * rootStride) + roundUp8 (votes * eth1VoteStride) +
  roundUp8 ((n + validators) * validatorStride) +
  roundUp8 ((n + validators) * balanceStride) +
  roundUp8 (attestations * pendingAttestationStride p) +
  roundUp8 (attestations * pendingAttestationStride p)

theorem exactSize_eq_parts (p : Preset) (n v e h t : Nat) :
    exactSize p n v e h t = partsSize p n v e h t := by
  simp only [exactSize, partsSize, pendingAttestationStride_eq, roundUp8]
  change _ + (n + v) * 136 + e * 72 + h * 32 + t * 848 =
    _ + (h * 32 + 7) / 8 * 8 + (e * 72 + 7) / 8 * 8 +
      ((n + v) * 128 + 7) / 8 * 8 + ((n + v) * 8 + 7) / 8 * 8 +
      (t * 424 + 7) / 8 * 8 + (t * 424 + 7) / 8 * 8
  omega

theorem exactSize_aligned (p : Preset) (n v e h t : Nat) :
    exactSize p n v e h t % 8 = 0 := by
  rw [exactSize_eq_parts]
  have hf : fixedBytes p % 8 = 0 := by cases p <;> decide
  simp only [partsSize, roundUp8]
  omega

theorem protocolCapacity (p : Preset) (n v e h t : Nat)
    (hb : protocolInputBound p n v e h t) : exactSize p n v e h t < 2 ^ 64 := by
  rcases p with _ | _
  · change n ≤ 4294967296 ∧ v ≤ 1099511627776 ∧ e ≤ 2048 ∧
      h ≤ 16777216 ∧ t ≤ 4096 at hb
    rw [exactSize, fixedBytes_mainnet, pendingAttestationStride_eq]
    change 2687464 + (n + v) * 136 + e * 72 + h * 32 + t * 848 < 2 ^ 64
    omega
  · change n ≤ 4294967296 ∧ v ≤ 1099511627776 ∧ e ≤ 32 ∧
      h ≤ 16777216 ∧ t ≤ 1024 at hb
    rw [exactSize, fixedBytes_minimal, pendingAttestationStride_eq]
    change 7144 + (n + v) * 136 + e * 72 + h * 32 + t * 848 < 2 ^ 64
    omega

def checkedTerm (acc count stride : UInt64) : Except ArithError UInt64 := do
  let bytes ← Uint64.mulChecked count stride
  Uint64.addChecked acc bytes

def checkedRegistry (p : Preset) (n validators : UInt64) : Except ArithError UInt64 := do
  let validatorCount ← Uint64.addChecked n validators
  checkedTerm (UInt64.ofNat (fixedBytes p)) validatorCount (UInt64.ofNat 136)

def checkedSize (p : Preset) (n : UInt64) (room : StateRoom) : Except ArithError UInt64 :=
  let validators := checkedRegistry p n room.validators
  let votes := validators >>= fun a => checkedTerm a room.eth1DataVotes (UInt64.ofNat eth1VoteStride)
  let roots := votes >>= fun a => checkedTerm a room.historicalRoots (UInt64.ofNat rootStride)
  roots >>= fun a => checkedTerm a room.pendingAttestations (UInt64.ofNat (2 * pendingAttestationStride p))

private theorem checkedAdd (a b : UInt64) :
    Uint64.addChecked a b =
      if a.toNat + b.toNat < 2 ^ 64 then
        .ok (UInt64.ofNat (a.toNat + b.toNat)) else .error .overflow := by
  unfold Uint64.addChecked
  split <;> rfl

private theorem checkedMul (a b : UInt64) :
    Uint64.mulChecked a b =
      if a.toNat * b.toNat < 2 ^ 64 then
        .ok (UInt64.ofNat (a.toNat * b.toNat)) else .error .overflow := by
  unfold Uint64.mulChecked
  split <;> rfl

theorem checkedTerm_eq (a n s : UInt64) :
    checkedTerm a n s =
      if a.toNat + n.toNat * s.toNat < 2 ^ 64 then
        .ok (UInt64.ofNat (a.toNat + n.toNat * s.toNat)) else .error .overflow := by
  unfold checkedTerm
  rw [checkedMul]
  split
  · rename_i h
    simp only [Bind.bind, Except.bind, checkedAdd, UInt64.toNat_ofNat', Nat.mod_eq_of_lt h]
  · rename_i h
    rw [ite_eq_right (by omega)]
    rfl

private def checkedNat (a : Nat) : Except ArithError UInt64 :=
  if a < 2 ^ 64 then .ok (UInt64.ofNat a) else .error .overflow

private theorem bindTerm (a : Nat) (n s : UInt64) :
    (checkedNat a >>= fun x => checkedTerm x n s) = checkedNat (a + n.toNat * s.toNat) := by
  unfold checkedNat
  by_cases h : a < 2 ^ 64
  · simp only [h, ite_true, Bind.bind, Except.bind, checkedTerm_eq, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt h]
  · have h' : ¬a + n.toNat * s.toNat < 2 ^ 64 := by omega
    simp only [h, h', ite_false, Bind.bind, Except.bind]

private theorem checkedRegistry_eq (p : Preset) (n v : UInt64) :
    checkedRegistry p n v = checkedNat (fixedBytes p + (n.toNat + v.toNat) * 136) := by
  unfold checkedRegistry checkedNat
  rw [checkedAdd]
  by_cases h : n.toNat + v.toNat < 2 ^ 64
  · simp only [h, ite_true, Bind.bind, Except.bind, checkedTerm_eq,
      UInt64.toNat_ofNat', Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (fixedBytes_lt p),
      show (136 : Nat) % 2 ^ 64 = 136 by decide]
  · have h' : ¬fixedBytes p + (n.toNat + v.toNat) * 136 < 2 ^ 64 := by omega
    simp only [h, h', ite_false, Bind.bind, Except.bind]

theorem checkedSize_eq (p : Preset) (n : UInt64) (r : StateRoom) :
    checkedSize p n r =
      if exactSize p n.toNat r.validators.toNat r.eth1DataVotes.toNat r.historicalRoots.toNat
          r.pendingAttestations.toNat < 2 ^ 64
      then .ok (UInt64.ofNat (exactSize p n.toNat r.validators.toNat r.eth1DataVotes.toNat
          r.historicalRoots.toNat r.pendingAttestations.toNat))
      else .error .overflow := by
  simp only [checkedSize, checkedRegistry_eq, bindTerm, exactSize,
    pendingAttestationStride_eq, show (UInt64.ofNat eth1VoteStride).toNat = eth1VoteStride by decide,
    show (UInt64.ofNat rootStride).toNat = rootStride by decide,
    show (UInt64.ofNat (2 * 424)).toNat = 2 * 424 by decide]
  rfl

def entry (_m : Memory) (a : Args) : Prop :=
  a.depositCount % 8 = 0 ∧ Fits a.depositCount 8 ∧
  a.room % 8 = 0 ∧ Fits a.room 80 ∧ a.size % 8 = 0 ∧ Fits a.size 8 ∧
  Apart a.depositCount 8 a.size 8 ∧ Apart a.room 80 a.size 8

def readable (_m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.depositCount 8 p ∨ Within a.room 80 p

def writable (_m : Memory) (a : Args) (p : Address) : Prop := Within a.size 8 p

def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  match checkedSize a.preset (UInt64.ofNat (u64At m a.depositCount)) (readRoom m a.room) with
  | .ok size => status = Status.OK ∧ HoldsU64 m' a.size size.toNat
  | .error _ => status = Status.INVALID_OVERFLOW ∧ SameBytes m m' a.size 8

def spec : Spec Args where
  name := "lantern_initialize_beacon_state_from_eth1_size"
  entry := entry
  readable := readable
  writable := writable
  state := fun _ _ _ => False
  resourceFootprint := fun _ _ _ => False
  result := result
  sufficient := fun _ _ => True
  secret := fun _ _ _ => False
  callees := []
  effects := fun _ _ _ actions => actions = []
  stackBound := fun _ _ _ => 112

theorem readLE_lt (m : Memory) (a k : Nat) : readLE m a k < 256 ^ k := by
  induction k generalizing a with
  | zero => simp [readLE]
  | succ k ih =>
    rw [readLE, Nat.pow_succ]
    have hbyte : (byteAt m a).toNat < 256 := (byteAt m a).toBitVec.isLt
    have hrest := ih (a + 1)
    omega

theorem u64At_lt (m : Memory) (a : Nat) : u64At m a < 2 ^ 64 := readLE_lt m a 8

def memorySize (m : Memory) (a : Args) : Nat :=
  exactSize a.preset (u64At m a.depositCount) (u64At m a.room)
    (u64At m (a.room + 8)) (u64At m (a.room + 48)) (u64At m (a.room + 56))

theorem result_iff (m : Memory) (a : Args) (status : Nat) (m' : Memory) :
    result m a status m' ↔
      if memorySize m a < 2 ^ 64 then
        status = Status.OK ∧ HoldsU64 m' a.size (memorySize m a)
      else status = Status.INVALID_OVERFLOW ∧ SameBytes m m' a.size 8 := by
  unfold result
  rw [checkedSize_eq]
  simp only [readRoom, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (u64At_lt _ _)]
  change (match (if memorySize m a < 2 ^ 64 then .ok (UInt64.ofNat (memorySize m a))
      else Except.error ArithError.overflow) with
    | .ok size => status = Status.OK ∧ HoldsU64 m' a.size size.toNat
    | .error _ => status = Status.INVALID_OVERFLOW ∧ SameBytes m m' a.size 8) ↔ _
  by_cases h : memorySize m a < 2 ^ 64
  · simp only [h, ite_true, UInt64.toNat_ofNat', Nat.mod_eq_of_lt h]
  · simp only [h, ite_false]

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a status m' _ _ h
  change result m a status m' at h
  rw [result_iff] at h
  split at h <;> rw [h.1] <;> decide

end Lantern.Reference.GenesisSize
