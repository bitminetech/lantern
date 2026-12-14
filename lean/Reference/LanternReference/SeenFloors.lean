import LanternReference.AppStoreSlot
import LanternReference.FinalizedSlot
import LanternReference.ComputeEpochAtSlot

namespace Lantern.Reference.SeenFloors

open Lantern.Contract Lantern.Models

def storeViewOffset : Nat := GetCurrentSlot.STORE_TIME_MS
def timeOffset : Nat := 0
def genesisOffset : Nat := GetCurrentSlot.STORE_GENESIS_TIME_MS - storeViewOffset
def durationOffset : Nat := GetCurrentSlot.STORE_SLOT_DURATION_MS - storeViewOffset
def viewBytes : Nat := durationOffset + 8

structure Args where
  preset : Preset
  timeView : Nat
  out : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) : List Nat := [a.timeView, a.out]

structure Entry (_ : Memory) (a : Args) : Prop where
  viewAligned : a.timeView % 8 = 0
  outAligned : a.out % 8 = 0
  viewFits : Fits a.timeView viewBytes
  outFits : Fits a.out 24
  apart : Apart a.timeView viewBytes a.out 24


def view (a : Args) : AppStoreSlot.Args := ⟨a.timeView,a.out⟩
def finalArgs (a : Args) : FinalizedSlot.Args := ⟨a.preset,a.timeView+56,a.out+16⟩
def timeMs (m : Memory) (a : Args) := AppStoreSlot.timeMs m (view a)
def genesisMs (m : Memory) (a : Args) := AppStoreSlot.genesisMs m (view a)
def durationMs (m : Memory) (a : Args) := AppStoreSlot.durationMs m (view a)
def slot (m : Memory) (a : Args) := AppStoreSlot.slot m (view a)
theorem slot_eq (m : Memory) (a : Args) :
    slot m a = (timeMs m a - genesisMs m a) / durationMs m a :=
  AppStoreSlot.slot_eq _ _
theorem slot_fits (m : Memory) (a : Args) : slot m a < 2^64 := AppStoreSlot.slot_fits _ _

def epoch (m : Memory) (a : Args) := ComputeEpochAtSlot.ref a.preset (slot m a)
def firstEpoch (m : Memory) (a : Args) := epoch m a - 3
def firstSync (m : Memory) (a : Args) := slot m a - 1
def finalized (m : Memory) (a : Args) := FinalizedSlot.slot m (finalArgs a)
abbrev shift := FinalizedSlot.shift
def finalWord (m : Memory) (a : Args) := addr (u64At m (a.timeView+56))
def high (m : Memory) (a : Args) := finalWord m a >>> (64 - shift a.preset)

theorem epochLt (m : Memory) (a : Args) : epoch m a < 2^64 :=
  ComputeEpochAtSlot.ref_lt _ _ (slot_fits m a)
theorem epochWord (m : Memory) (a : Args) :
    addr (slot m a) >>> shift a.preset = addr (epoch m a) := by
  rw [← BitVec.toNat_inj,BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (slot_fits m a),Nat.mod_eq_of_lt (epochLt m a),epoch,
    ComputeEpochAtSlot.ref_eq_shift _ _ (slot_fits m a)]
  rw [show shift a.preset = ComputeEpochAtSlot.log2SlotsPerEpoch a.preset by cases a.preset <;> rfl]

theorem finalEq (m : Memory) (a : Args) :
    (if high m a = 0 then finalWord m a <<< shift a.preset else -1) = addr (finalized m a) := by
  change FinalizedSlot.outputWord m (finalArgs a) = _
  unfold finalized
  rw [← FinalizedSlot.outputWord_correct]
  rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (BitVec.isLt _)]

theorem floorBounds (m : Memory) (a : Args) :
    firstEpoch m a < 2^64 ∧ firstSync m a < 2^64 ∧ finalized m a < 2^64 := by
  refine ⟨Nat.lt_of_le_of_lt (Nat.sub_le ..) (epochLt _ _),
    Nat.lt_of_le_of_lt (Nat.sub_le ..) (slot_fits _ _),?_⟩
  unfold finalized
  rw [← FinalizedSlot.outputWord_correct]
  exact BitVec.isLt _

def readable (_ : Memory) (a : Args) (p : Address) : Prop :=
  Within a.timeView 16 p ∨ Within (a.timeView + durationOffset) 8 p ∨ Within (a.timeView+56) 8 p

def writable (_ : Memory) (a : Args) (p : Address) : Prop := Within a.out 24 p

def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧ HoldsU64 m' a.out (firstEpoch m a) ∧
    HoldsU64 m' (a.out+8) (firstSync m a) ∧ HoldsU64 m' (a.out+16) (finalized m a)

def stackBytes : Isa → Nat
  | .x86_64 => 8
  | .arm64 | .riscv64 => 0

def spec : Spec Args where
  name := "lantern_seen_floors"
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
  Or.inr (Or.inl (by simpa only [Nat.add_zero] using inside (off := 0) (durationFit he) (by decide) hj))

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
  exact ⟨word (fun _ hj => by simpa only [AppStoreSlot.timeOffset,view,Nat.add_zero] using readTime he hj),
    word (fun _ hj => readGenesis he hj), word (fun _ hj => readDuration he hj)⟩

theorem finalFit {m : Memory} {a : Args} (he : Entry m a) : Fits (a.timeView+56) 8 := by
  have h : a.timeView + 416 ≤ 2^64 := he.viewFits
  unfold Fits;omega

theorem readFinal {m : Memory} {a : Args} (he : Entry m a) {j : Nat} (hj : j < 8) :
    readable m a (addr (a.timeView+56) + addr j) :=
  Or.inr (Or.inr (by simpa only [Nat.add_zero] using inside (off := 0) (finalFit he) (by decide) hj))

theorem finalAgree {m₁ m₂ : Memory} {a : Args} (he : Entry m₁ a)
    (agree : ∀ p, readable m₁ a p → m₁ p = m₂ p) : high m₁ a = high m₂ a := by
  have h : u64At m₁ (a.timeView+56) = u64At m₂ (a.timeView+56) := by
    apply readLE_congr
    intro j hj
    rw [show addr (a.timeView+56+j) = addr (a.timeView+56) + addr j from BitVec.ofNat_add ..]
    exact agree _ (readFinal he hj)
  simp only [high,finalWord,h]

abbrev ControlTrace (machine : Machine Args)
    (executed : machine.Env → machine.Final → List Address → Prop) : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Address), Entry m₁ a → Entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, readable m₁ a p → m₁ p = m₂ p) →
    executed e₁ f₁ pcs₁ → executed e₂ f₂ pcs₂ → pcs₁ = pcs₂

end Lantern.Reference.SeenFloors
