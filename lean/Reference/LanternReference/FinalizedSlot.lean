import LanternReference.AppStoreSlot

namespace Lantern.Reference.FinalizedSlot

open Lantern.Contract
open EthLib.Consensus

abbrev finalizedEpochOffset : Nat := 64
abbrev wordBytes : Nat := 8
abbrev sentinel : Nat := 2 ^ 64 - 1

structure Args where
  preset : Lantern.Models.Preset
  epoch : Nat
  out : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) : List Nat := [a.epoch, a.out]

structure Entry (_ : Memory) (a : Args) : Prop where
  epochAligned : a.epoch % 8 = 0
  outAligned : a.out % 8 = 0
  epochFits : Fits a.epoch wordBytes
  outFits : Fits a.out wordBytes
  apart : Apart a.epoch wordBytes a.out wordBytes

def ethPreset : Lantern.Models.Preset → EthLib.Consensus.Preset
  | .minimal => .minimal
  | .mainnet => .mainnet

def shift : Lantern.Models.Preset → Nat
  | .minimal => 3
  | .mainnet => 5

theorem pinnedSlots (p : Lantern.Models.Preset) :
    (ethPreset p).SLOTS_PER_EPOCH.toNat = 2 ^ shift p := by
  cases p <;> decide

def epochAt (m : Memory) (a : Args) : UInt64 := UInt64.ofNat (u64At m a.epoch)

def raw (m : Memory) (a : Args) : Except EthLib.Base.ArithError Slot :=
  computeStartSlotAtEpoch (ethPreset a.preset) (epochAt m a)

def encode : Except EthLib.Base.ArithError Slot → Nat
  | .ok slot => slot.toNat
  | .error _ => sentinel

def slot (m : Memory) (a : Args) : Nat := encode (raw m a)

theorem raw_eq (p : Lantern.Models.Preset) (epoch : UInt64) :
    computeStartSlotAtEpoch (ethPreset p) epoch =
      if epoch.toNat * 2 ^ shift p < 2 ^ 64 then
        .ok (UInt64.ofNat (epoch.toNat * 2 ^ shift p))
      else .error .overflow := by
  unfold computeStartSlotAtEpoch EthLib.Base.Uint64.mulChecked
  rw [pinnedSlots]
  split
  · congr 1
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_mul, pinnedSlots, UInt64.toNat_ofNat']
  · rfl

theorem compareThreshold (p : Lantern.Models.Preset) (n : Nat) :
    n / 2 ^ (64 - shift p) = 0 ↔ n * 2 ^ shift p < 2 ^ 64 := by
  cases p <;> simp only [shift] <;> omega

theorem noSentinel (p : Lantern.Models.Preset) {n : Nat} (h : n * 2 ^ shift p < 2 ^ 64) :
    n * 2 ^ shift p ≠ sentinel := by
  cases p <;> simp only [shift, sentinel] <;> omega

theorem checkedWord (p : Lantern.Models.Preset) (x : BitVec 64) :
    encode (computeStartSlotAtEpoch (ethPreset p) (UInt64.ofNat x.toNat)) =
      (if x >>> (64 - shift p) = 0 then x <<< shift p else (-1 : BitVec 64)).toNat := by
  rw [raw_eq, UInt64.toNat_ofNat_of_lt' x.isLt]
  have htest : x >>> (64 - shift p) = 0 ↔ x.toNat * 2 ^ shift p < 2 ^ 64 := by
    rw [← BitVec.toNat_inj, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    change x.toNat / 2 ^ (64 - shift p) = 0 ↔ _
    exact compareThreshold p x.toNat
  by_cases h : x.toNat * 2 ^ shift p < 2 ^ 64
  · rw [ite_eq_left h, ite_eq_left (htest.mpr h)]
    simp only [encode, UInt64.toNat_ofNat', BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  · rw [ite_eq_right h, ite_eq_right (fun hx => h (htest.mp hx))]
    rfl

def high (m : Memory) (a : Args) : BitVec 64 :=
  addr (u64At m a.epoch) >>> (64 - shift a.preset)

def outputWord (m : Memory) (a : Args) : BitVec 64 :=
  if high m a = 0 then addr (u64At m a.epoch) <<< shift a.preset else -1

theorem outputWord_correct (m : Memory) (a : Args) :
    (outputWord m a).toNat = slot m a := by
  have h := checkedWord a.preset (addr (u64At m a.epoch))
  change encode (computeStartSlotAtEpoch (ethPreset a.preset)
    (UInt64.ofNat (addr (u64At m a.epoch)).toNat)) = (outputWord m a).toNat at h
  rw [show (addr (u64At m a.epoch)).toNat = u64At m a.epoch from
    UInt64.toNat_ofNat_of_lt' (GetCurrentSlot.u64At_lt _ _)] at h
  exact h.symm

theorem sentinel_iff_overflow (p : Lantern.Models.Preset) (epoch : UInt64) :
    encode (computeStartSlotAtEpoch (ethPreset p) epoch) = sentinel ↔
      computeStartSlotAtEpoch (ethPreset p) epoch = .error .overflow := by
  simp only [raw_eq]
  split
  · rename_i h
    simp only [encode, UInt64.toNat_ofNat_of_lt' h, noSentinel p h, reduceCtorEq]
  · simp only [encode]

def readable (_ : Memory) (a : Args) (p : Address) : Prop := Within a.epoch wordBytes p
def writable (_ : Memory) (a : Args) (p : Address) : Prop := Within a.out wordBytes p

def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧ HoldsU64 m' a.out (slot m a)

def spec : Spec Args where
  name := "lantern_finalized_slot"
  entry := Entry
  readable := readable
  writable := writable
  state _ _ _ := False
  resourceFootprint _ _ _ := False
  result := result
  sufficient _ _ := True
  secret _ _ _ := False
  callees := []
  effects _ _ _ actions := actions = []
  stackBound
    | .x86_64, _, _ => 8
    | _, _, _ => 0

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a status m' _ _ h
  change result m a status m' at h
  rw [h.1]
  decide

/-- The input address is the actual Store field. The caller supplies an independently
established enclosing extent and an output separate from the entire Store. -/
theorem entryFromStore {m : Memory} {base extent out : Nat}
    (preset : Lantern.Models.Preset)
    (baseAligned : base % 8 = 0) (outAligned : out % 8 = 0)
    (field : finalizedEpochOffset + wordBytes ≤ extent)
    (storeFits : Fits base extent) (outFits : Fits out wordBytes)
    (apart : Apart base extent out wordBytes) :
    Entry m ⟨preset, base + finalizedEpochOffset, out⟩ := by
  change 72 ≤ extent at field
  simp only [Fits, Apart] at storeFits apart
  refine ⟨?_, outAligned, ?_, outFits, ?_⟩ <;>
    simp only [Fits, Apart, finalizedEpochOffset, wordBytes] <;> omega

theorem storeProjection
    {p : Lantern.Models.Preset} {fork : EthLib.Base.Fork} (store : Store (ethPreset p) fork)
    (m : Memory) (base out : Nat)
    (field : u64At m (base + finalizedEpochOffset) = store.finalizedCheckpoint.epoch.toNat) :
    raw m ⟨p, base + finalizedEpochOffset, out⟩ =
      computeStartSlotAtEpoch (ethPreset p) store.finalizedCheckpoint.epoch := by
  simp [raw, epochAt, field]

/-- Result from the named check before any later protocol checks. An earlier
result of this operation bypasses the finalized checkpoint check. -/
def orderedCheck (inclusive : Bool) (prior : Option Nat) (computed : Nat) (wire : Nat) : Nat :=
  match prior with
  | some outcome => outcome
  | none =>
    if computed = sentinel then Status.INVALID_OVERFLOW
    else if (if inclusive then wire < computed else wire ≤ computed)
    then Status.GOSSIP_IGNORE else Status.OK

def ethCheck (inclusive : Bool) (prior : Option Nat)
    (computed : Except EthLib.Base.ArithError Slot) (wire : Nat) : Nat :=
  match prior with
  | some outcome => outcome
  | none =>
    match computed with
    | .error _ => Status.INVALID_OVERFLOW
    | .ok expected =>
      if (if inclusive then wire < expected.toNat else wire ≤ expected.toNat)
      then Status.GOSSIP_IGNORE else Status.OK

theorem orderedCheck_eq (p : Lantern.Models.Preset) (epoch : UInt64)
    (inclusive : Bool) (prior : Option Nat) (wire : Nat) :
    let checked := computeStartSlotAtEpoch (ethPreset p) epoch
    orderedCheck inclusive prior (encode checked) wire = ethCheck inclusive prior checked wire := by
  simp only [raw_eq]
  cases prior with
  | some _ => rfl
  | none =>
    split
    · rename_i h
      simp only [orderedCheck, ethCheck, encode, UInt64.toNat_ofNat_of_lt' h,
        noSentinel p h, ite_false]
    · rfl

/-- A sidecar checked early for pruning defers arithmetic outcomes to the
ordered protocol validation. A future slot has already been screened. -/
def sidecarPrune (computed wire : Nat) : Bool :=
  computed != sentinel && decide (wire ≤ computed)

theorem freshHeaderRulesOutCellOverflow
    {p : Lantern.Models.Preset} {headerEpoch cellEpoch : UInt64} {headerSlot : Slot}
    (unchangedEpoch : cellEpoch = headerEpoch)
    (headerChecked : computeStartSlotAtEpoch (ethPreset p) headerEpoch = .ok headerSlot) :
    computeStartSlotAtEpoch (ethPreset p) cellEpoch ≠ .error .overflow := by
  rw [unchangedEpoch, headerChecked]
  simp

private theorem readLE_congr {m₁ m₂ : Memory} {base n : Nat}
    (h : ∀ i, i < n → m₁ (addr (base + i)) = m₂ (addr (base + i))) :
    readLE m₁ base n = readLE m₂ base n := by
  induction n generalizing base with
  | zero => rfl
  | succ k ih =>
    unfold readLE
    have b0 : byteAt m₁ base = byteAt m₂ base := by
      unfold byteAt
      congr 1
      simpa using h 0 (by omega)
    have tail : readLE m₁ (base + 1) k = readLE m₂ (base + 1) k := by
      apply ih
      intro i hi
      simpa [Nat.add_assoc, Nat.add_comm 1] using h (i + 1) (by omega)
    rw [b0, tail]

theorem publicEpoch {m₁ m₂ : Memory} {a : Args} (h : Entry m₁ a)
    (agree : ∀ p, readable m₁ a p → m₁ p = m₂ p) :
    u64At m₁ a.epoch = u64At m₂ a.epoch := by
  apply readLE_congr
  intro i hi
  apply agree
  change Within a.epoch 8 (addr (a.epoch + i))
  rw [show addr (a.epoch + i) = addr a.epoch + addr i from BitVec.ofNat_add ..]
  simpa only [Nat.add_zero] using AppStoreSlot.inside (off := 0) h.epochFits (by decide) hi

end Lantern.Reference.FinalizedSlot
