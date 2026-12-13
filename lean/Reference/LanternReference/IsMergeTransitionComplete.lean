import EthLib.Consensus.Transition.Execution
import LanternReference.AllZero

/-! Bellatrix's latest execution header emptiness test, over the portable state layout. -/
namespace Lantern.Reference.IsMergeTransitionComplete

open Lantern.Reference Lantern.Contract Lantern.Models
open EthLib.Consensus EthLib.Serialization.Ssz

structure Args where
  preset : Lantern.Models.Preset
  state : Nat
  out : Nat
  stateBytes : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) : List Nat := [a.state, a.out]

def ethPreset : Lantern.Models.Preset → EthLib.Consensus.Preset
  | .mainnet => .mainnet
  | .minimal => .minimal

def headerPart : Lantern.Models.Preset → Nat
  | .mainnet => 0x29c258
  | .minimal => 0x2858

def stateFixed (p : Lantern.Models.Preset) : Nat := headerPart p + 16

def headerFixed : Nat := 0x230

def headerOffset (m : Memory) (a : Args) : Nat := u64At m (a.state + headerPart a.preset)

def headerBase (m : Memory) (a : Args) : Nat := a.state + headerOffset m a

def extraOffset (m : Memory) (a : Args) : Nat := u64At m (headerBase m a + 0x1c0)

def extraCount (m : Memory) (a : Args) : Nat := u64At m (headerBase m a + 0x1c8)

/-- The full state extent is supplied by the borrow. The header is a singleton
in the last state part. The extra-data byte list is its last and only part. -/
structure Entry (m : Memory) (a : Args) : Prop where
  stateAligned : a.state % 8 = 0
  outAligned : a.out % 8 = 0
  stateFits : Fits a.state a.stateBytes
  outFits : Fits a.out 8
  apart : Apart a.out 8 a.state a.stateBytes
  stateSize : u64At m a.state ≤ a.stateBytes
  headerStart : stateFixed a.preset ≤ headerOffset m a
  headerAligned : headerOffset m a % 8 = 0
  headerCount : u64At m (a.state + headerPart a.preset + 8) = 1
  headerSize : headerOffset m a + u64At m (headerBase m a) ≤ u64At m a.state
  extraStart : headerFixed ≤ extraOffset m a
  extraAligned : extraOffset m a % 8 = 0
  extraLimit : extraCount m a ≤ (ethPreset a.preset).MAX_EXTRA_DATA_BYTES.toNat
  extraSize : extraOffset m a + extraCount m a ≤ u64At m (headerBase m a)

theorem Entry.headerFits {m : Memory} {a : Args} (h : Entry m a) :
    headerOffset m a + headerFixed ≤ a.stateBytes := by
  have := h.stateSize
  have := h.headerSize
  have := h.extraStart
  have := h.extraSize
  omega

theorem Entry.headerBaseAligned {m : Memory} {a : Args} (h : Entry m a) :
    headerBase m a % 8 = 0 := by
  simp [headerBase, Nat.add_mod, h.stateAligned, h.headerAligned]

private def vectorAt (m : Memory) (base n : Nat) : Vector UInt8 n :=
  Vector.ofFn fun i => byteAt m (base + i.val)

private def extraAt (m : Memory) (a : Args) :
    SszList UInt8 (ethPreset a.preset).MAX_EXTRA_DATA_BYTES.toNat :=
  if h : extraCount m a ≤ (ethPreset a.preset).MAX_EXTRA_DATA_BYTES.toNat then
    ⟨Array.ofFn fun i : Fin (extraCount m a) => byteAt m (headerBase m a + extraOffset m a + i.val),
      by simpa using h⟩
  else ⟨#[], Nat.zero_le _⟩

def headerAt (m : Memory) (a : Args) : ExecutionPayloadHeader (ethPreset a.preset) .bellatrix :=
  let b := headerBase m a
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
    transactionsRoot := vectorAt m (b + 0x210) 32
    withdrawalsRoot := fun h => absurd h (by decide)
    blobGasUsed := fun h => absurd h (by decide)
    excessBlobGas := fun h => absurd h (by decide) }

/-- Only the decoded header participates in the pinned predicate. -/
def stateAt (m : Memory) (a : Args) : BeaconState (ethPreset a.preset) .bellatrix where
  genesisTime := 0
  genesisValidatorsRoot := Vector.replicate 32 0
  slot := 0
  forkVersions := ⟨Vector.replicate 4 0, Vector.replicate 4 0, 0⟩
  latestBlockHeader := ⟨0, 0, Vector.replicate 32 0, Vector.replicate 32 0, Vector.replicate 32 0⟩
  blockRoots := .ofVector (Vector.replicate _ (Vector.replicate 32 0))
  stateRoots := .ofVector (Vector.replicate _ (Vector.replicate 32 0))
  historicalRoots := ⟨#[], by simp⟩
  eth1Data := fun _ => ⟨Vector.replicate 32 0, 0, Vector.replicate 32 0⟩
  eth1DataVotes := fun _ => ⟨#[], by simp⟩
  eth1DepositIndex := fun _ => 0
  validators := .ofData #[] (by cases a.preset <;> decide)
  balances := ⟨#[], by cases a.preset <;> decide⟩
  randaoMixes := .ofVector (Vector.replicate _ (Vector.replicate 32 0))
  slashings := .ofVector (Vector.replicate _ 0)
  previousEpochAttestations := fun h => absurd h (by decide)
  currentEpochAttestations := fun h => absurd h (by decide)
  previousEpochParticipation := fun _ => ⟨#[], by rfl⟩
  currentEpochParticipation := fun _ => ⟨#[], by rfl⟩
  justificationBits := ⟨Vector.replicate _ false⟩
  previousJustifiedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  currentJustifiedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  finalizedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  inactivityScores := fun _ => ⟨#[], by rfl⟩
  currentSyncCommittee := fun _ => .of (SyncCommittee.empty _)
  nextSyncCommittee := fun _ => .of (SyncCommittee.empty _)
  latestExecutionPayloadHeader := fun _ => headerAt m a
  latestBlockHash := fun h => absurd h (by decide)
  nextWithdrawalIndex := fun h => absurd h (by decide)
  nextWithdrawalValidatorIndex := fun h => absurd h (by decide)
  historicalSummaries := fun h => absurd h (by decide)
  depositRequestsStartIndex := fun h => absurd h.1 (by decide)
  depositBalanceToConsume := fun h => absurd h (by decide)
  exitBalanceToConsume := fun h => absurd h (by decide)
  earliestExitEpoch := fun h => absurd h (by decide)
  consolidationBalanceToConsume := fun h => absurd h (by decide)
  earliestConsolidationEpoch := fun h => absurd h (by decide)
  pendingDeposits := fun h => absurd h (by decide)
  pendingPartialWithdrawals := fun h => absurd h (by decide)
  pendingConsolidations := fun h => absurd h (by decide)
  proposerLookahead := fun h => absurd h (by decide)
  builders := fun h => absurd h (by decide)
  nextWithdrawalBuilderIndex := fun h => absurd h (by decide)
  executionPayloadAvailability := fun h => absurd h (by decide)
  builderPendingPayments := fun h => absurd h (by decide)
  builderPendingWithdrawals := fun h => absurd h (by decide)
  latestExecutionPayloadBid := fun h => absurd h (by decide)
  payloadExpectedWithdrawals := fun h => absurd h (by decide)
  ptcWindow := fun h => absurd h (by decide)

def flag (m : Memory) (a : Args) : Nat :=
  if isMergeTransitionComplete (stateAt m a) (by decide) then 1 else 0

theorem pinned_projection (m : Memory) (a : Args)
    (s : BeaconState (ethPreset a.preset) .bellatrix)
    (h : s.latestExecutionPayloadHeader (by decide) = headerAt m a) :
    flag m a = if isMergeTransitionComplete s (by decide) then 1 else 0 := by
  simp [flag, isMergeTransitionComplete, h, stateAt]

def spanZero (m : Memory) (base length : Nat) : Prop :=
  ∀ i, i < length → m (addr (base + i)) = 0#8

def headerZero (m : Memory) (a : Args) : Prop :=
  let b := headerBase m a
  spanZero m (b + 0x8) 404 ∧ spanZero m (b + 0x1a0) 32 ∧ extraCount m a = 0 ∧
    spanZero m (b + 0x1d0) 64 ∧ spanZero m (b + 0x210) 32

theorem spanZero_split (m : Memory) (b n k : Nat) :
    spanZero m b (n + k) ↔ spanZero m b n ∧ spanZero m (b + n) k := by
  constructor
  · intro h
    exact ⟨fun i hi => h i (by omega),
      fun i hi => by simpa [Nat.add_assoc] using h (n + i) (by omega)⟩
  · rintro ⟨h₁, h₂⟩ i hi
    by_cases hn : i < n
    · exact h₁ i hn
    · have heq : b + n + (i - n) = b + i := by omega
      simpa only [heq] using h₂ (i - n) (by omega)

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

theorem readLE_bound (m : Memory) (base n : Nat) :
    readLE m base n < 256 ^ n := by
  induction n generalizing base with
  | zero => simp [readLE]
  | succ n ih =>
    have hb := (m (addr base)).isLt
    change (m (addr base)).toNat < 256 at hb
    have ht := ih (base + 1)
    rw [Nat.pow_succ]
    change (m (addr base)).toNat + 256 * readLE m (base + 1) n < 256 ^ n * 256
    omega

theorem readLE_zero (m : Memory) (base n : Nat) :
    readLE m base n = 0 ↔ spanZero m base n := by
  induction n generalizing base with
  | zero => simp [readLE, spanZero]
  | succ n ih =>
    have hs := spanZero_split m base 1 n
    rw [show 1 + n = n + 1 by omega] at hs
    rw [hs]
    change ((m (addr base)).toNat + 256 * readLE m (base + 1) n = 0) ↔ _
    have hb : (m (addr base)).toNat = 0 ↔ spanZero m base 1 := by
      constructor
      · intro h i hi
        have heq : i = 0 := by omega
        subst i
        apply BitVec.eq_of_toNat_eq
        simpa using h
      · intro h
        have h' := congrArg BitVec.toNat (h 0 (by decide))
        simpa using h'
    rw [← hb, ← ih]
    omega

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
  rw [extraAt, dite_eq_left h.extraLimit, SszList.mk.injEq, ← Array.size_eq_zero_iff]
  simp

private theorem noShapella {α : Type} (f g : EthLib.Base.Since .shapella .bellatrix α) : f = g := by
  funext h
  exact absurd h (by decide)

private theorem noDencun {α : Type} (f g : EthLib.Base.Since .dencun .bellatrix α) : f = g := by
  funext h
  exact absurd h (by decide)

private theorem headerFields {preset : EthLib.Consensus.Preset}
    (x y : ExecutionPayloadHeader preset .bellatrix) :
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
      x.transactionsRoot = y.transactionsRoot := by
  cases x with
  | mk xp xf xs xr xl xv xn xgl xgu xt xe xbf xb xtr xw xbg xeg =>
    cases y with
    | mk yp yf ys yr yl yv yn ygl ygu yt ye ybf yb ytr yw ybg yeg =>
      have hh := @ExecutionPayloadHeader.mk.injEq preset .bellatrix
        xp xf xs xr xl xv xn xgl xgu xt xe xbf xb xtr xw xbg xeg
        yp yf ys yr yl yv yn ygl ygu yt ye ybf yb ytr yw ybg yeg
      rw [hh]
      exact and_congr_right (fun _ => and_congr_right (fun _ => by
        simp only [noShapella xw yw, noDencun xbg ybg, noDencun xeg yeg, and_true]))

private theorem headerAt_empty {m : Memory} {a : Args} (h : Entry m a) :
    headerAt m a = .empty (ethPreset a.preset) .bellatrix ↔ headerZero m a := by
  have hb : (ethPreset a.preset).BYTES_PER_LOGS_BLOOM.toNat = 256 := by
    cases a.preset <;> decide
  rw [headerFields]
  simp only [headerAt, ExecutionPayloadHeader.empty, vectorAt_zero, uint64_zero, uint256_zero,
    extraAt_empty h, hb]
  have h₁ := spanZero_split m (headerBase m a + 0x8) 32 (20 + (32 + (32 + (256 + 32))))
  have h₂ := spanZero_split m (headerBase m a + 0x28) 20 (32 + (32 + (256 + 32)))
  have h₃ := spanZero_split m (headerBase m a + 0x3c) 32 (32 + (256 + 32))
  have h₄ := spanZero_split m (headerBase m a + 0x5c) 32 (256 + 32)
  have h₅ := spanZero_split m (headerBase m a + 0x7c) 256 32
  have h₆ := spanZero_split m (headerBase m a + 0x1a0) 8 (8 + (8 + 8))
  have h₇ := spanZero_split m (headerBase m a + 0x1a8) 8 (8 + 8)
  have h₈ := spanZero_split m (headerBase m a + 0x1b0) 8 8
  have h₉ := spanZero_split m (headerBase m a + 0x1d0) 32 32
  unfold headerZero
  dsimp only
  rw [h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉]
  simp only [and_assoc]

open Classical in
theorem flag_eq {m : Memory} {a : Args} (h : Entry m a) :
    flag m a = if headerZero m a then 0 else 1 := by
  classical
  unfold flag isMergeTransitionComplete
  change (if headerAt m a != .empty (ethPreset a.preset) .bellatrix then 1 else 0) = _
  by_cases hz : headerZero m a
  · have he := (headerAt_empty h).mpr hz
    simp [he, hz]
  · have he : headerAt m a ≠ .empty (ethPreset a.preset) .bellatrix :=
      fun he => hz ((headerAt_empty h).mp he)
    have hb : (headerAt m a != .empty (ethPreset a.preset) .bellatrix) = true := bne_iff_ne.mpr he
    simp [hb, hz]


def readable (_ : Memory) (a : Args) (p : Address) : Prop := Within a.state a.stateBytes p

def writable (_ : Memory) (a : Args) (p : Address) : Prop := Within a.out 8 p

def isPublic (m : Memory) (a : Args) (p : Address) : Prop :=
  Within (a.state + headerPart a.preset) 8 p ∨
    Within (headerBase m a + 0x8) 404 p ∨ Within (headerBase m a + 0x1a0) 32 p ∨
    Within (headerBase m a + 0x1c8) 8 p ∨ Within (headerBase m a + 0x1d0) 64 p ∨
    Within (headerBase m a + 0x210) 32 p


theorem within_addr {b n j : Nat} (hfit : Fits b n) (hj : j < n) :
    Within b n (addr (b + j)) := by
  have he : b + j < 2 ^ 64 := by unfold Fits at hfit; omega
  unfold Within
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt he]
  omega

theorem Entry.offsetFits {m : Memory} {a : Args} (he : Entry m a) :
    Fits (a.state + headerPart a.preset) 8 := by
  have h₁ := he.stateFits
  have h₂ := he.headerFits
  have h₃ := he.headerStart
  unfold Fits at *
  unfold stateFixed at h₃
  omega

theorem Entry.subHeaderFits {m : Memory} {a : Args} (he : Entry m a)
    {off len : Nat} (h : off + len ≤ headerFixed) :
    Fits (headerBase m a + off) len := by
  have h₁ := he.stateFits
  have h₂ := he.headerFits
  unfold Fits at *
  unfold headerBase
  omega

theorem Entry.offsetReadable {m : Memory} {a : Args} (he : Entry m a) (p : Address) :
    Within (a.state + headerPart a.preset) 8 p → readable m a p := by
  have h₂ := he.headerFits
  have h₃ := he.headerStart
  unfold readable Within stateFixed at *
  omega

theorem Entry.headerReadable {m : Memory} {a : Args} (he : Entry m a)
    {off len : Nat} (h : off + len ≤ headerFixed) (p : Address) :
    Within (headerBase m a + off) len p → readable m a p := by
  have h₂ := he.headerFits
  unfold readable Within headerBase
  omega

theorem Entry.outputApart {m : Memory} {a : Args} (he : Entry m a) (p : Address) :
    writable m a p → ¬ readable m a p := by
  unfold writable readable Within
  rcases he.apart with h | h <;> omega

abbrev SamePublicBytes (m₁ m₂ : Memory) (a : Args) :=
  ∀ p, readable m₁ a p → ¬¬isPublic m₁ a p → m₁ p = m₂ p

theorem headerBase_public {m₁ m₂ : Memory} {a : Args}
    (he : Entry m₁ a) (h : SamePublicBytes m₁ m₂ a) :
    headerBase m₁ a = headerBase m₂ a := by
  unfold headerBase headerOffset u64At
  congr 1
  apply AllZero.readLE_agree
  intro i hi
  have hw := within_addr he.offsetFits hi
  exact h _ (he.offsetReadable _ hw) (fun hnp => hnp (.inl hw))

theorem extraCount_public {m₁ m₂ : Memory} {a : Args}
    (he : Entry m₁ a) (h : SamePublicBytes m₁ m₂ a) :
    extraCount m₁ a = extraCount m₂ a := by
  unfold extraCount u64At
  rw [← headerBase_public he h]
  apply AllZero.readLE_agree
  intro i hi
  have hw := within_addr (he.subHeaderFits (off := 0x1c8) (by decide : 0x1c8 + 8 ≤ headerFixed)) hi
  exact h _ (he.headerReadable (by decide : 0x1c8 + 8 ≤ headerFixed) _ hw)
    (fun hnp => hnp (.inr (.inr (.inr (.inl hw)))))

theorem spanZero_congr {m₁ m₂ : Memory} {b n : Nat}
    (h : ∀ i, i < n → m₁ (addr (b + i)) = m₂ (addr (b + i))) :
    spanZero m₁ b n ↔ spanZero m₂ b n := by
  constructor
  · intro hzero i hi
    rw [← h i hi, hzero i hi]
  · intro hzero i hi
    rw [h i hi, hzero i hi]

theorem spanZero_public {m₁ m₂ : Memory} {a : Args}
    (he : Entry m₁ a) (h : SamePublicBytes m₁ m₂ a) {off len : Nat}
    (hfit : off + len ≤ headerFixed)
    (hp : ∀ p, Within (headerBase m₁ a + off) len p → isPublic m₁ a p) :
    spanZero m₁ (headerBase m₁ a + off) len ↔ spanZero m₂ (headerBase m₂ a + off) len := by
  rw [← headerBase_public he h]
  apply spanZero_congr
  intro i hi
  have hw := within_addr (he.subHeaderFits hfit) hi
  exact h _ (he.headerReadable hfit _ hw) (fun hnp => hnp (hp _ hw))

/-- Regions read by the four actual helper calls, in order. -/
inductive Scan where
  | packed | words | feeAndHash | transactions
  deriving DecidableEq, Repr

def Scan.offset : Scan → Nat
  | .packed => 0x8
  | .words => 0x1a0
  | .feeAndHash => 0x1d0
  | .transactions => 0x210

def Scan.length : Scan → Nat
  | .packed => 404
  | .words => 32
  | .feeAndHash => 64
  | .transactions => 32

theorem Scan.fits (s : Scan) : s.offset + s.length ≤ headerFixed := by
  cases s <;> decide

theorem Scan.aligned (s : Scan) : s.offset % 8 = 0 := by
  cases s <;> decide

def Scan.base (s : Scan) (m : Memory) (a : Args) := headerBase m a + s.offset

def Scan.zero (s : Scan) (m : Memory) (a : Args) := spanZero m (s.base m a) s.length

theorem Scan.public (s : Scan) (m : Memory) (a : Args) (p : Address)
    (h : Within (s.base m a) s.length p) : isPublic m a p := by
  cases s
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inr (.inl h))))
  · exact .inr (.inr (.inr (.inr (.inr h))))

theorem Scan.zeroPublic (s : Scan) {m₁ m₂ : Memory} {a : Args}
    (he : Entry m₁ a) (h : SamePublicBytes m₁ m₂ a) :
    s.zero m₁ a ↔ s.zero m₂ a :=
  spanZero_public he h s.fits (s.public m₁ a)

open Classical in
theorem Scan.leafFlag (s : Scan) (m before : Memory) (a : Args) (length out : Nat)
    (hcount : u64At before length = s.length)
    (hspan : ∀ i, i < s.length → before (addr (s.base m a + i)) = m (addr (s.base m a + i))) :
    AllZero.flag before ⟨s.base m a, length, out⟩ =
      if s.zero m a then 1 else 0 := by
  change AllZero.flag before ⟨s.base m a, length, out⟩ =
    (if s.zero m a then 1 else 0)
  have hz : AllZero.allZeroBytes before ⟨s.base m a, length, out⟩ = true ↔ s.zero m a := by
    rw [AllZero.allZeroBytes_iff, show AllZero.count before ⟨s.base m a, length, out⟩ = s.length from hcount]
    exact spanZero_congr hspan
  by_cases h : s.zero m a
  · simp [AllZero.flag, hz.mpr h, h]
  · have hfalse : AllZero.allZeroBytes before ⟨s.base m a, length, out⟩ = false :=
      Bool.eq_false_iff.mpr (fun b => h (hz.mp b))
    simp [AllZero.flag, hfalse, h]

open Classical in
theorem flag_public {m₁ m₂ : Memory} {a : Args}
    (he₁ : Entry m₁ a) (he₂ : Entry m₂ a) (h : SamePublicBytes m₁ m₂ a) :
    flag m₁ a = flag m₂ a := by
  rw [flag_eq he₁, flag_eq he₂]
  have hh : headerZero m₁ a ↔ headerZero m₂ a := by
    change Scan.packed.zero m₁ a ∧ Scan.words.zero m₁ a ∧ extraCount m₁ a = 0 ∧
      Scan.feeAndHash.zero m₁ a ∧ Scan.transactions.zero m₁ a ↔
      Scan.packed.zero m₂ a ∧ Scan.words.zero m₂ a ∧ extraCount m₂ a = 0 ∧
      Scan.feeAndHash.zero m₂ a ∧ Scan.transactions.zero m₂ a
    simp only [Scan.zeroPublic .packed he₁ h, Scan.zeroPublic .words he₁ h,
      Scan.zeroPublic .feeAndHash he₁ h, Scan.zeroPublic .transactions he₁ h, extraCount_public he₁ h]
  simp [hh]

def stackBound (isa : Isa) (_ : Memory) (_ : Args) : Nat :=
  match isa with
  | .x86_64 => 136
  | .arm64 => 128
  | .riscv64 => 128

def spec : Spec Args where
  name := "lantern_is_merge_transition_complete"
  entry := Entry
  readable := readable
  writable := writable
  state := fun _ _ _ => False
  result := fun m a status m' => status = Status.OK ∧ HoldsU64 m' a.out (flag m a)
  sufficient := fun _ _ => True
  secret := fun m a p => ¬isPublic m a p
  callees := ["lantern_all_zero"]
  stackBound := stackBound

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro _ _ _ _ _ _ hr
  rw [hr.1]
  decide

end Lantern.Reference.IsMergeTransitionComplete
