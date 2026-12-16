import LanternReference.IsMergeTransitionComplete

namespace Lantern.Reference.MergeTransitionBlock

open Lantern.Contract Lantern.Models
open EthLib.Consensus EthLib.Serialization.Ssz
export Lantern.Reference.IsMergeTransitionComplete (ethPreset headerPart stateFixed headerBase headerOffset
  headerAt headerZero stateAt spanZero spanZero_split readLE_bound readLE_zero)

set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

structure Args extends IsMergeTransitionComplete.Args where
  body : Nat
  bodyBytes : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.state,a.body,a.out]

def payloadPart : Lantern.Models.Preset → Nat
  | .mainnet => 448
  | .minimal => 392

def payloadOffset (m : Memory) (a : Args) := u64At m (a.body + payloadPart a.preset)
def payloadBase (m : Memory) (a : Args) := a.body + payloadOffset m a
def extraOffset (m : Memory) (a : Args) := u64At m (payloadBase m a + 448)
def extraCount (m : Memory) (a : Args) := u64At m (payloadBase m a + 456)
def txCount (m : Memory) (a : Args) := u64At m (payloadBase m a + 536)

structure Entry (m : Memory) (a : Args) extends IsMergeTransitionComplete.Entry m a.toArgs where
  bodyAligned : a.body % 8 = 0
  bodyFits : Fits a.body a.bodyBytes
  apartBody : Apart a.out 8 a.body a.bodyBytes
  bodySize : u64At m a.body ≤ a.bodyBytes
  payloadStart : payloadPart a.preset + 16 ≤ payloadOffset m a
  payloadAligned : payloadOffset m a % 8 = 0
  payloadCount : u64At m (a.body + payloadPart a.preset + 8) = 1
  payloadSize : payloadOffset m a + u64At m (payloadBase m a) ≤ u64At m a.body
  fixed : 544 ≤ u64At m (payloadBase m a)
  extraBound : extraCount m a ≤ (ethPreset a.preset).MAX_EXTRA_DATA_BYTES.toNat
  txBound : txCount m a ≤ (ethPreset a.preset).MAX_TRANSACTIONS_PER_PAYLOAD.toNat

def Readable (a : Args) (q : Address) :=
  Within a.state a.stateBytes q ∨ Within a.body a.bodyBytes q

def Writable (a : Args) (q : Address) := Within a.out 8 q

private def vectorAt (m : Memory) (base n : Nat) : Vector UInt8 n :=
  Vector.ofFn fun i => byteAt m (base + i.val)

private def extraAt (m : Memory) (a : Args) :
    SszList UInt8 (ethPreset a.preset).MAX_EXTRA_DATA_BYTES.toNat :=
  if h : extraCount m a ≤ (ethPreset a.preset).MAX_EXTRA_DATA_BYTES.toNat then
    ⟨Array.ofFn fun i : Fin (extraCount m a) => byteAt m (payloadBase m a + extraOffset m a + i.val),
      by simpa using h⟩
  else ⟨#[], Nat.zero_le _⟩

def payloadAt (m : Memory) (a : Args) (txs : Transactions (ethPreset a.preset) .bellatrix) :
    ExecutionPayload (ethPreset a.preset) .bellatrix :=
  let b := payloadBase m a
  { parentHash := vectorAt m (b + 0x8) 32
    feeRecipient := vectorAt m (b + 0x28) 20
    stateRoot := vectorAt m (b + 0x3c) 32
    receiptsRoot := vectorAt m (b + 0x5c) 32
    logsBloom := vectorAt m (b + 0x7c) _
    prevRandao := vectorAt m (b + 0x17c) 32
    blockNumber := UInt64.ofNat (u64At m (b + 0x1a0))
    gasLimit := UInt64.ofNat (u64At m (b + 0x1a8))
    gasUsed := UInt64.ofNat (u64At m (b + 0x1b0))
    timestamp := UInt64.ofNat (u64At m (b + 0x1b8))
    extraData := extraAt m a
    baseFeePerGas := BitVec.ofNat 256 (readLE m (b + 0x1d0) 32)
    blockHash := vectorAt m (b + 0x1f0) 32
    transactions := txs
    withdrawals := fun h => absurd h (by decide)
    blobGasUsed := fun h => absurd h (by decide)
    excessBlobGas := fun h => absurd h (by decide)
    blockAccessList := fun h => absurd h (by decide)
    slotNumber := fun h => absurd h (by decide) }

/-- Transaction contents do not affect emptiness. A witness of the observed count
    suffices for evaluation. The agreement theorem quantifies over every list. -/
def txsAt (m : Memory) (a : Args) : Transactions (ethPreset a.preset) .bellatrix :=
  if h : txCount m a ≤ (ethPreset a.preset).MAX_TRANSACTIONS_PER_PAYLOAD.toNat then
    ⟨Array.replicate (txCount m a) ⟨#[],withinBound_zero _⟩, by
      rw [Array.size_replicate]
      exact decide_eq_true h⟩
  else ⟨#[],withinBound_zero _⟩

def bodyAt (m : Memory) (a : Args) : BeaconBlockBody (ethPreset a.preset) .bellatrix where
  randaoReveal := Vector.replicate _ 0
  eth1Data := fun _ => ⟨Vector.replicate _ 0,0,Vector.replicate _ 0⟩
  graffiti := Vector.replicate _ 0
  proposerSlashings := ⟨#[],withinBound_zero _⟩
  attesterSlashings := ⟨#[],withinBound_zero _⟩
  attestations := ⟨#[],withinBound_zero _⟩
  deposits := fun _ => ⟨#[],withinBound_zero _⟩
  voluntaryExits := ⟨#[],withinBound_zero _⟩
  syncAggregate := fun _ => ⟨⟨Vector.replicate _ false⟩, Vector.replicate _ 0⟩
  executionPayload := fun _ => payloadAt m a (txsAt m a)
  blsToExecutionChanges := fun h => absurd h (by decide)
  blobKzgCommitments := fun h => absurd h (by decide)
  executionRequests := fun h => absurd h (by decide)
  signedExecutionPayloadBid := fun h => absurd h (by decide)
  payloadAttestations := fun h => absurd h (by decide)
  parentExecutionRequests := fun h => absurd h (by decide)

def payloadZero (m : Memory) (a : Args) : Prop :=
  let b := payloadBase m a
  spanZero m (b + 8) 404 ∧ spanZero m (b + 416) 32 ∧ extraCount m a = 0 ∧
    spanZero m (b + 464) 64 ∧ txCount m a = 0

private theorem vectorAt_zero (m : Memory) (base n : Nat) :
    vectorAt m base n = Vector.replicate n 0 ↔ spanZero m base n := by
  constructor
  · intro h i hi
    have h' := congrArg (fun v : Vector UInt8 n => v[i]) h
    simp only [vectorAt, Vector.getElem_ofFn, Vector.getElem_replicate] at h'
    exact congrArg UInt8.toBitVec h'
  · intro h
    apply Vector.ext
    intro i hi
    simp only [vectorAt, Vector.getElem_ofFn, Vector.getElem_replicate, byteAt]
    exact UInt8.eq_of_toBitVec_eq (h i hi)

private theorem uint64_zero (m : Memory) (base : Nat) :
    UInt64.ofNat (u64At m base) = 0 ↔ spanZero m base 8 := by
  have hb : readLE m base 8 < 2 ^ 64 := readLE_bound m base 8
  rw [← readLE_zero]
  change UInt64.ofNat (readLE m base 8) = 0 ↔ readLE m base 8 = 0
  constructor
  · intro h
    have h' := congrArg UInt64.toNat h
    change readLE m base 8 % (2 ^ 64) = 0 at h'
    rw [Nat.mod_eq_of_lt hb] at h'
    exact h'
  · intro h
    simp [h]

private theorem uint256_zero (m : Memory) (base : Nat) :
    BitVec.ofNat 256 (readLE m base 32) = 0 ↔ spanZero m base 32 := by
  have hb : readLE m base 32 < 2 ^ 256 := readLE_bound m base 32
  rw [← readLE_zero]
  constructor
  · intro h
    have h' := congrArg BitVec.toNat h
    simpa [Nat.mod_eq_of_lt hb] using h'
  · intro h
    simp [h]

private theorem extraAt_empty {m : Memory} {a : Args} (h : Entry m a) :
    extraAt m a = ⟨#[], Nat.zero_le _⟩ ↔ extraCount m a = 0 := by
  rw [extraAt, dite_eq_left h.extraBound, SszList.mk.injEq, ← Array.size_eq_zero_iff]
  simp

private theorem noShapella {α : Type} (f g : EthLib.Base.Since .shapella .bellatrix α) : f = g := by
  funext h
  exact absurd h (by decide)

private theorem noDencun {α : Type} (f g : EthLib.Base.Since .dencun .bellatrix α) : f = g := by
  funext h
  exact absurd h (by decide)


private theorem noGloas {α : Type} (f g : EthLib.Base.Since .glamsterdam .bellatrix α) : f = g := by
  funext h
  exact absurd h (by decide)

private theorem payloadFields {preset : EthLib.Consensus.Preset}
    (x y : ExecutionPayload preset .bellatrix) :
    x = y ↔
      x.parentHash = y.parentHash ∧
      x.feeRecipient = y.feeRecipient ∧
      x.stateRoot = y.stateRoot ∧
      x.receiptsRoot = y.receiptsRoot ∧
      x.logsBloom = y.logsBloom ∧
      x.prevRandao = y.prevRandao ∧
      x.blockNumber = y.blockNumber ∧
      x.gasLimit = y.gasLimit ∧
      x.gasUsed = y.gasUsed ∧
      x.timestamp = y.timestamp ∧
      x.extraData = y.extraData ∧
      x.baseFeePerGas = y.baseFeePerGas ∧
      x.blockHash = y.blockHash ∧
      x.transactions = y.transactions := by
  cases x with
  | mk xp xf xs xr xl xv xn xgl xgu xt xe xbf xb xtr xw xbg xeg xba xsn =>
    cases y with
    | mk yp yf ys yr yl yv yn ygl ygu yt ye ybf yb ytr yw ybg yeg yba ysn =>
      have hh := @ExecutionPayload.mk.injEq preset .bellatrix
        xp xf xs xr xl xv xn xgl xgu xt xe xbf xb xtr xw xbg xeg xba xsn
        yp yf ys yr yl yv yn ygl ygu yt ye ybf yb ytr yw ybg yeg yba ysn
      rw [hh]
      exact and_congr_right (fun _ => and_congr_right (fun _ => by
        simp only [noShapella xw yw, noDencun xbg ybg, noDencun xeg yeg, noGloas xba yba, noGloas xsn ysn, and_true]))

private theorem payloadAt_empty {m : Memory} {a : Args} (h : Entry m a)
    (txs : Transactions (ethPreset a.preset) .bellatrix) (sz : txs.data.size = txCount m a) :
    payloadAt m a txs = .empty (ethPreset a.preset) .bellatrix ↔ payloadZero m a := by
  have hb : (ethPreset a.preset).BYTES_PER_LOGS_BLOOM.toNat = 256 := by
    cases a.preset <;> decide
  have tx : txs = ⟨#[],withinBound_zero _⟩ ↔ txCount m a = 0 := by
    cases txs
    rw [ForkList.mk.injEq,← Array.size_eq_zero_iff,← sz]
  rw [payloadFields]
  simp only [payloadAt, ExecutionPayload.empty, vectorAt_zero, uint64_zero, uint256_zero,
    extraAt_empty h, hb,tx]
  have h₁ := spanZero_split m (payloadBase m a + 0x8) 32 (20 + (32 + (32 + (256 + 32))))
  have h₂ := spanZero_split m (payloadBase m a + 0x28) 20 (32 + (32 + (256 + 32)))
  have h₃ := spanZero_split m (payloadBase m a + 0x3c) 32 (32 + (256 + 32))
  have h₄ := spanZero_split m (payloadBase m a + 0x5c) 32 (256 + 32)
  have h₅ := spanZero_split m (payloadBase m a + 0x7c) 256 32
  have h₆ := spanZero_split m (payloadBase m a + 0x1a0) 8 (8 + (8 + 8))
  have h₇ := spanZero_split m (payloadBase m a + 0x1a8) 8 (8 + 8)
  have h₈ := spanZero_split m (payloadBase m a + 0x1b0) 8 8
  have h₉ := spanZero_split m (payloadBase m a + 0x1d0) 32 32
  unfold payloadZero
  dsimp only
  rw [h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉]
  simp only [and_assoc]


def ref (m : Memory) (a : Args) : Nat :=
  if isMergeTransitionBlock (stateAt m a.toArgs) (bodyAt m a) (by decide) then 1 else 0

def Represents (m : Memory) (a : Args)
    (st : BeaconState (ethPreset a.preset) .bellatrix)
    (b : BeaconBlockBody (ethPreset a.preset) .bellatrix) : Prop :=
  st.latestExecutionPayloadHeader (by decide) = headerAt m a.toArgs ∧
  ∃ txs : Transactions (ethPreset a.preset) .bellatrix, txs.data.size = txCount m a ∧ b.executionPayload (by decide) = payloadAt m a txs

theorem represented {m : Memory} {a : Args} (he : Entry m a) :
    Represents m a (stateAt m a.toArgs) (bodyAt m a) := by
  refine ⟨rfl,txsAt m a,?_,rfl⟩
  simp [txsAt,he.txBound]

open Classical in
theorem eval {m : Memory} {a : Args} (he : Entry m a)
    {st : BeaconState (ethPreset a.preset) .bellatrix}
    {b : BeaconBlockBody (ethPreset a.preset) .bellatrix} (h : Represents m a st b) :
    (if isMergeTransitionBlock st b (by decide) then 1 else 0 : Nat) =
    if headerZero m a.toArgs then (if payloadZero m a then 0 else 1) else 0 := by
  obtain ⟨hdr,txs,sz,body⟩ := h
  have comp := IsMergeTransitionComplete.flag_eq he.toEntry
  rw [IsMergeTransitionComplete.pinned_projection m a.toArgs st hdr] at comp
  have blk := payloadAt_empty he txs sz
  unfold isMergeTransitionBlock
  rw [body]
  by_cases hp : payloadZero m a
  · rw [ite_eq_left hp,blk.mpr hp]
    simp
  · rw [ite_eq_right hp,show (payloadAt m a txs != .empty (ethPreset a.preset) .bellatrix) = true from
      bne_iff_ne.mpr (mt blk.mp hp)]
    have decideCase (v : Bool) (q : Prop) [Decidable q]
        (e : (if v then 1 else 0 : Nat) = if q then 0 else 1) :
        (if (!v && true) then 1 else 0 : Nat) = if q then 1 else 0 := by
      cases v <;> by_cases h : q <;> simp [h] at e ⊢
    exact decideCase _ _ comp

open Classical in
theorem refEq {m : Memory} {a : Args} (he : Entry m a) :
    ref m a = if headerZero m a.toArgs then (if payloadZero m a then 0 else 1) else 0 :=
  eval he (represented he)

theorem agrees {m : Memory} {a : Args} (he : Entry m a)
    {st : BeaconState (ethPreset a.preset) .bellatrix}
    {b : BeaconBlockBody (ethPreset a.preset) .bellatrix} (h : Represents m a st b) :
    ref m a = if isMergeTransitionBlock st b (by decide) then 1 else 0 :=
  (refEq he).trans (eval he h).symm

def result (m : Memory) (a : Args) (status : Nat) (f : Memory) :=
  status = 0 ∧ HoldsU64 f a.out (ref m a) ∧
  ∀ st b, Represents m a st b → ref m a = if isMergeTransitionBlock st b (by decide) then 1 else 0

def spec : Spec Args where
  name := "lantern_is_merge_transition_block"
  entry := Entry
  readable := fun _ a => Readable a
  writable := fun _ a => Writable a
  state := fun _ _ _ => False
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
  intro m a s f _ _ h
  rw [h.1]
  decide

abbrev ControlTrace (machine : Machine Args)
    (executed : machine.Env → machine.Final → List Address → Prop) : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Address), Entry m₁ a → Entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    executed e₁ f₁ pcs₁ → executed e₂ f₂ pcs₂ → pcs₁ = pcs₂

end Lantern.Reference.MergeTransitionBlock
