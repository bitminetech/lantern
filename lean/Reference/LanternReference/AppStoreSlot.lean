import LanternReference.GetCurrentSlot

/-! The Store time view shared by slot-calculation callers. -/
namespace Lantern.Reference.AppStoreSlot

open Lantern.Contract
open Lantern.Models
open EthLib.Consensus

def storeViewOffset : Nat := GetCurrentSlot.STORE_TIME_MS
def timeOffset : Nat := 0
def genesisOffset : Nat := GetCurrentSlot.STORE_GENESIS_TIME_MS - storeViewOffset
def durationOffset : Nat := GetCurrentSlot.STORE_SLOT_DURATION_MS - storeViewOffset
def viewBytes : Nat := durationOffset + 8

structure Args where
  timeView : Nat
  out : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) : List Nat := [a.timeView, a.out]

structure Entry (_ : Memory) (a : Args) : Prop where
  viewAligned : a.timeView % 8 = 0
  outAligned : a.out % 8 = 0
  viewFits : Fits a.timeView viewBytes
  outFits : Fits a.out 8
  apart : Apart a.timeView viewBytes a.out 8

def timeMs (m : Memory) (a : Args) : Nat := u64At m (a.timeView + timeOffset)
def genesisMs (m : Memory) (a : Args) : Nat := u64At m (a.timeView + genesisOffset)
def durationMs (m : Memory) (a : Args) : Nat := u64At m (a.timeView + durationOffset)

def configAt (m : Memory) (a : Args) : Config :=
  { Config.mainnet with SLOT_DURATION_MS := UInt64.ofNat (durationMs m a) }

def storeAt (m : Memory) (a : Args) : Store .mainnet .phase0 :=
  { GetCurrentSlot.storeAt m ⟨0, 0⟩ with
    timeMs := UInt64.ofNat (timeMs m a)
    genesisTimeMs := UInt64.ofNat (genesisMs m a) }

def raw (m : Memory) (a : Args) : Except ForkChoiceError Slot :=
  (storeAt m a).getCurrentSlot (configAt m a)

/-- ETHLIB's result depends on exactly these three words at every preset and fork. -/
theorem getCurrentSlot_projection {preset fork} (store : Store preset fork) (config : Config) :
    store.getCurrentSlot config =
      (computeSlotAtTimeMs config store.genesisTimeMs store.timeMs).mapError .arith := rfl

/-- The app publishes zero for either reachable arithmetic error. -/
def slot (m : Memory) (a : Args) : Nat :=
  match raw m a with
  | .ok n => n.toNat
  | .error _ => 0

theorem raw_underflow {m : Memory} {a : Args} (h : timeMs m a < genesisMs m a) :
    raw m a = .error (.arith (.underflow (UInt64.ofNat (timeMs m a)) (UInt64.ofNat (genesisMs m a)))) := by
  have ht : (UInt64.ofNat (timeMs m a)).toNat = timeMs m a :=
    UInt64.toNat_ofNat_of_lt' (GetCurrentSlot.u64At_lt _ _)
  have hg : (UInt64.ofNat (genesisMs m a)).toNat = genesisMs m a :=
    UInt64.toNat_ofNat_of_lt' (GetCurrentSlot.u64At_lt _ _)
  have hnot : ¬UInt64.ofNat (genesisMs m a) ≤ UInt64.ofNat (timeMs m a) := by
    change ¬((UInt64.ofNat (genesisMs m a)).toNat ≤ (UInt64.ofNat (timeMs m a)).toNat)
    omega
  unfold raw Store.getCurrentSlot computeSlotAtTimeMs
  change Except.mapError ForkChoiceError.arith
    (EthLib.Base.Uint64.subChecked (UInt64.ofNat (timeMs m a)) (UInt64.ofNat (genesisMs m a)) >>=
      fun d => EthLib.Base.Uint64.divChecked d (UInt64.ofNat (durationMs m a))) = _
  simp [EthLib.Base.Uint64.subChecked, hnot, Bind.bind, Except.bind, Except.mapError]

theorem raw_at_or_after {m : Memory} {a : Args} (h : genesisMs m a ≤ timeMs m a) :
    raw m a =
      if durationMs m a = 0 then .error (.arith .divisionByZero)
      else .ok ((UInt64.ofNat (timeMs m a) - UInt64.ofNat (genesisMs m a)) /
          UInt64.ofNat (durationMs m a)) := by
  have ht : (UInt64.ofNat (timeMs m a)).toNat = timeMs m a :=
    UInt64.toNat_ofNat_of_lt' (GetCurrentSlot.u64At_lt _ _)
  have hg : (UInt64.ofNat (genesisMs m a)).toNat = genesisMs m a :=
    UInt64.toNat_ofNat_of_lt' (GetCurrentSlot.u64At_lt _ _)
  have hd : (UInt64.ofNat (durationMs m a)).toNat = durationMs m a :=
    UInt64.toNat_ofNat_of_lt' (GetCurrentSlot.u64At_lt _ _)
  have hle : UInt64.ofNat (genesisMs m a) ≤ UInt64.ofNat (timeMs m a) := by
    change (UInt64.ofNat (genesisMs m a)).toNat ≤ (UInt64.ofNat (timeMs m a)).toNat
    omega
  have hz : UInt64.ofNat (durationMs m a) = 0 ↔ durationMs m a = 0 := by
    constructor
    · intro eq
      have v := congrArg UInt64.toNat eq
      simpa [hd] using v
    · intro eq
      rw [eq]; rfl
  unfold raw Store.getCurrentSlot computeSlotAtTimeMs
  change Except.mapError ForkChoiceError.arith
    (EthLib.Base.Uint64.subChecked (UInt64.ofNat (timeMs m a)) (UInt64.ofNat (genesisMs m a)) >>=
      fun d => EthLib.Base.Uint64.divChecked d (UInt64.ofNat (durationMs m a))) = _
  by_cases hn : durationMs m a = 0 <;>
    simp [EthLib.Base.Uint64.subChecked, hle, EthLib.Base.Uint64.divChecked,
      hz, hn, Bind.bind, Except.bind, Except.mapError]

theorem slot_eq (m : Memory) (a : Args) :
    slot m a = (timeMs m a - genesisMs m a) / durationMs m a := by
  by_cases h : timeMs m a < genesisMs m a
  · simp [slot, raw_underflow h, Nat.sub_eq_zero_of_le (Nat.le_of_lt h)]
  rw [slot, raw_at_or_after (by omega)]
  by_cases hz : durationMs m a = 0
  · simp [hz]
  rw [ite_eq_right hz]
  change ((UInt64.ofNat (timeMs m a) - UInt64.ofNat (genesisMs m a)) /
    UInt64.ofNat (durationMs m a)).toNat = _
  have ht : (UInt64.ofNat (timeMs m a)).toNat = timeMs m a :=
    UInt64.toNat_ofNat_of_lt' (GetCurrentSlot.u64At_lt _ _)
  have hg : (UInt64.ofNat (genesisMs m a)).toNat = genesisMs m a :=
    UInt64.toNat_ofNat_of_lt' (GetCurrentSlot.u64At_lt _ _)
  have hd : (UInt64.ofNat (durationMs m a)).toNat = durationMs m a :=
    UInt64.toNat_ofNat_of_lt' (GetCurrentSlot.u64At_lt _ _)
  have hle : UInt64.ofNat (genesisMs m a) ≤ UInt64.ofNat (timeMs m a) := by
    change (UInt64.ofNat (genesisMs m a)).toNat ≤ (UInt64.ofNat (timeMs m a)).toNat
    omega
  rw [UInt64.toNat_div, UInt64.toNat_sub_of_le _ _ hle, ht, hg, hd]

theorem slot_fits (m : Memory) (a : Args) : slot m a < 2 ^ 64 := by
  rw [slot_eq]
  have ht : timeMs m a < 2^64 := GetCurrentSlot.u64At_lt _ _
  exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.div_le_self _ _) (Nat.sub_le ..)) ht

def readable (_ : Memory) (a : Args) (p : Address) : Prop :=
  Within a.timeView 16 p ∨ Within (a.timeView + durationOffset) 8 p

def writable (_ : Memory) (a : Args) (p : Address) : Prop :=
  Within a.out 8 p

def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧ HoldsU64 m' a.out (slot m a)

def stackBytes : Isa → Nat
  | .x86_64 => 8
  | .arm64 | .riscv64 => 0

def spec : Spec Args where
  name := "lantern_app_store_slot"
  entry := Entry
  readable := readable
  writable := writable
  state _ _ _ := False
  resourceFootprint _ _ _ := False
  result := result
  sufficient _ _ := True
  secret _ _ _ := False
  callees := []
  effects _ _ _ effs := effs = []
  stackBound isa _ _ := stackBytes isa

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a status m' _ _ hr
  change result m a status m' at hr
  rw [hr.1]
  decide

/-- The real App borrow uses the complete Store's independently established extent. -/
theorem entryFromStore {m : Memory} {base extent out : Nat}
    (baseAligned : base % 8 = 0) (outAligned : out % 8 = 0)
    (storeFixed : GetCurrentSlot.STORE_FIXED ≤ extent)
    (storeFits : Fits base extent) (outFits : Fits out 8)
    (disjoint : Apart base extent out 8) :
    Entry m ⟨base + storeViewOffset, out⟩ := by
  have h0 : storeViewOffset = 8 := rfl
  have h1 : viewBytes = 416 := rfl
  have h2 : GetCurrentSlot.STORE_FIXED = 2224 := rfl
  simp only [Fits, Apart, h2] at storeFixed storeFits outFits disjoint
  refine ⟨?_, outAligned, ?_, outFits, ?_⟩ <;>
    simp only [Fits, Apart, h0, h1] <;> omega

theorem layoutProjection (m : Memory) (base out : Nat) :
    let a := Args.mk (base + storeViewOffset) out
    let s := GetCurrentSlot.Args.mk base out
    timeMs m a = GetCurrentSlot.timeMs m s ∧
      genesisMs m a = GetCurrentSlot.genesisTimeMs m s ∧
      durationMs m a = GetCurrentSlot.slotDurationMs m s := by
  simp only [timeMs, genesisMs, durationMs, GetCurrentSlot.timeMs, GetCurrentSlot.genesisTimeMs,
    GetCurrentSlot.slotDurationMs, timeOffset, genesisOffset, durationOffset, storeViewOffset,
    GetCurrentSlot.STORE_TIME_MS, GetCurrentSlot.STORE_GENESIS_TIME_MS,
    GetCurrentSlot.STORE_SLOT_DURATION_MS, GetCurrentSlot.STORE_CONFIG,
    GetCurrentSlot.CONFIG_SLOT_DURATION_MS, Nat.add_zero, Nat.add_assoc,
    show 16 - 8 = 8 from rfl, show 296 + 120 - 8 = 408 from rfl,
    show 8 + 8 = 16 from rfl, show 8 + 408 = 296 + 120 from rfl, and_self]

/-- Byte ranges used by the portable projection. -/
theorem timeFit {m : Memory} {a : Args} (he : Entry m a) : Fits a.timeView 16 := by
  have h := he.viewFits
  change a.timeView + 416 ≤ 2^64 at h
  unfold Fits
  omega

theorem durationFit {m : Memory} {a : Args} (he : Entry m a) :
    Fits (a.timeView + durationOffset) 8 := by
  simpa only [Fits, viewBytes, Nat.add_assoc] using he.viewFits

theorem inside {base n off j : Nat} (fits : Fits base n) (word : off + 8 ≤ n) (within : j < 8) :
    Within base n (addr (base + off) + addr j) := by
  have fit : base + off + j < 2^64 := by unfold Fits at fits; omega
  rw [← show addr (base + off + j) = addr (base + off) + addr j from BitVec.ofNat_add ..]
  unfold Within
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit]
  omega

theorem readTime {m : Memory} {a : Args} (he : Entry m a) {j : Nat} (hj : j < 8) :
    readable m a (addr a.timeView + addr j) :=
  Or.inl (by simpa only [Nat.add_zero] using inside (off := 0) (timeFit he) (by decide) hj)

theorem readGenesis {m : Memory} {a : Args} (he : Entry m a) {j : Nat} (hj : j < 8) :
    readable m a (addr (a.timeView + 8) + addr j) :=
  Or.inl (inside (off := 8) (timeFit he) (by decide) hj)

theorem readDuration {m : Memory} {a : Args} (he : Entry m a) {j : Nat} (hj : j < 8) :
    readable m a (addr (a.timeView + durationOffset) + addr j) :=
  Or.inr (by simpa only [Nat.add_zero] using inside (off := 0) (durationFit he) (by decide) hj)

theorem writeSlot {m : Memory} {a : Args} (he : Entry m a) {j : Nat} (hj : j < 8) :
    writable m a (addr a.out + addr j) := by
  simpa only [writable, Nat.add_zero] using inside (off := 0) he.outFits (by decide) hj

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

theorem publicValues {m₁ m₂ : Memory} {a : Args} (he : Entry m₁ a)
    (agree : ∀ p, readable m₁ a p → m₁ p = m₂ p) :
    timeMs m₁ a = timeMs m₂ a ∧ genesisMs m₁ a = genesisMs m₂ a ∧
      durationMs m₁ a = durationMs m₂ a := by
  have word {base : Nat} (h : ∀ j < 8, readable m₁ a (addr base + addr j)) :
      u64At m₁ base = u64At m₂ base := by
    apply readLE_congr
    intro j hj
    have eq : addr (base+j) = addr base + addr j := BitVec.ofNat_add ..
    rw [eq]
    exact agree _ (h _ hj)
  exact ⟨word (fun _ hj => by simpa only [timeOffset, Nat.add_zero] using readTime he hj),
    word (fun _ hj => readGenesis he hj), word (fun _ hj => readDuration he hj)⟩

abbrev ControlTrace (machine : Machine Args)
    (executed : machine.Env → machine.Final → List Address → Prop) : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Address), Entry m₁ a → Entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, readable m₁ a p → m₁ p = m₂ p) →
    executed e₁ f₁ pcs₁ → executed e₂ f₂ pcs₂ → pcs₁ = pcs₂

end Lantern.Reference.AppStoreSlot
