import EthLib.Consensus.ForkChoice.Head
import LanternReference.ComputeEpochAtSlot
import LanternReference.GetMaxPayloadGasLimit
import EthLib.Base.Proofs.ByteOrder
import LanternReference.SeenSize

namespace Lantern.Reference.CommitteeFraction

open Lantern.Models Lantern.Contract EthLib.Base

structure Args where
  preset : Preset
  total : Nat
  percent : Nat
  out : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.total,a.percent,a.out]

def Readable (a : Args) (p : Address) :=
  Within a.total 8 p ∨ Within a.percent 8 p

structure Entry (m : Memory) (a : Args) : Prop where
  totalAligned : a.total % 8 = 0
  totalFit : Fits a.total 8
  percentAligned : a.percent % 8 = 0
  percentFit : Fits a.percent 8
  outAligned : a.out % 8 = 0
  outFits : Fits a.out 8
  apartTotal : Apart a.out 8 a.total 8
  apartPercent : Apart a.out 8 a.percent 8

open EthLib.Consensus
open ComputeEpochAtSlot (toEthLibPreset log2SlotsPerEpoch slotsPerEpoch slotsPerEpoch_eq_pow)

/-- Fork choice caches the total balance of the unslashed active validators. -/
def reference (p : Lantern.Models.Preset) (total percent : UInt64) : Except ForkChoiceError Gwei := do
  let weight ← (Uint64.divChecked total (toEthLibPreset p).SLOTS_PER_EPOCH).mapError .arith
  return (← (Uint64.mulChecked weight percent).mapError .arith) / 100

theorem from_state {p : Lantern.Models.Preset} {fork : EthLib.Base.Fork}
    (state : BeaconState (toEthLibPreset p) fork) (total percent : UInt64)
    (cache : getTotalBalance state ((unslashedActiveBalances state).map (·.1)) = .ok total) :
    calculateCommitteeFraction state percent = reference p total percent := by
  unfold calculateCommitteeFraction
  rw [cache]
  rfl

def ref (m : Memory) (a : Args) : Option Nat :=
  (reference a.preset (UInt64.ofNat (SeenSize.ethRead m a.total 8))
    (UInt64.ofNat (SeenSize.ethRead m a.percent 8))).toOption.map UInt64.toNat

def weight (m : Memory) (a : Args) := u64At m a.total >>> log2SlotsPerEpoch a.preset
def product (m : Memory) (a : Args) := weight m a * u64At m a.percent

theorem weight_lt (m : Memory) (a : Args) : weight m a < 2^64 := by
  unfold weight
  rw [Nat.shiftRight_eq_div_pow]
  exact Nat.lt_of_le_of_lt (Nat.div_le_self ..) (SeenSize.u64At_lt m a.total)

private theorem reference_nat (p : Lantern.Models.Preset) (x y : UInt64) :
    (reference p x y).toOption.map UInt64.toNat =
      if x.toNat / slotsPerEpoch p * y.toNat < 2^64 then
        some (x.toNat / slotsPerEpoch p * y.toNat / 100) else none := by
  have nz : (toEthLibPreset p).SLOTS_PER_EPOCH ≠ 0 := by cases p <;> decide
  let w := x / (toEthLibPreset p).SLOTS_PER_EPOCH
  have hw : w.toNat = x.toNat / slotsPerEpoch p := UInt64.toNat_div ..
  rw [← hw]
  have div : Uint64.divChecked x (toEthLibPreset p).SLOTS_PER_EPOCH = .ok w := by
    rw [Uint64.divChecked,ite_eq_right nz]
  unfold reference
  rw [div]
  by_cases good : w.toNat * y.toNat < 2^64
  · have mul : Uint64.mulChecked w y = .ok (w*y) := by rw [Uint64.mulChecked,ite_eq_left good]
    rw [ite_eq_left good]
    change ((do
      let z ← (Uint64.mulChecked w y).mapError ForkChoiceError.arith
      pure (z / 100)) : Except ForkChoiceError UInt64).toOption.map UInt64.toNat = _
    rw [mul]
    change some ((w*y)/(100 : UInt64)).toNat = _
    rw [UInt64.toNat_div,UInt64.toNat_mul,Nat.mod_eq_of_lt good]
    rfl
  · have mul : Uint64.mulChecked w y = .error .overflow := by rw [Uint64.mulChecked,ite_eq_right good]
    rw [ite_eq_right good]
    change ((do
      let z ← (Uint64.mulChecked w y).mapError ForkChoiceError.arith
      pure (z / 100)) : Except ForkChoiceError UInt64).toOption.map UInt64.toNat = _
    rw [mul]
    rfl

theorem ref_eq (m : Memory) (a : Args) :
    ref m a = if product m a < 2^64 then some (product m a / 100) else none := by
  unfold ref product weight
  rw [reference_nat, SeenSize.ethRead_eq, SeenSize.ethRead_eq]
  unfold u64At
  rw [UInt64.toNat_ofNat_of_lt' (show readLE m a.total 8 < 2^64 from SeenSize.u64At_lt m a.total),
      UInt64.toNat_ofNat_of_lt' (show readLE m a.percent 8 < 2^64 from SeenSize.u64At_lt m a.percent),
      slotsPerEpoch_eq_pow,Nat.shiftRight_eq_div_pow]

def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  match ref m a with
  | none => status = Status.INVALID_OVERFLOW
  | some v => status = Status.OK ∧ HoldsU64 m' a.out v

def spec : Spec Args where
  name := "lantern_committee_fraction"
  entry := Entry
  readable := fun _ a x => Readable a x
  writable := fun _ a x => Within a.out 8 x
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

  intro m a status m' _ _ h
  change result m a status m' at h
  unfold result at h
  split at h
  · rw [h]; decide
  · rw [h.1]; decide

abbrev ControlTrace (machine : Machine Args)
    (executed : machine.Env → machine.Final → List Address → Prop) : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Address), Entry m₁ a → Entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    executed e₁ f₁ pcs₁ → executed e₂ f₂ pcs₂ → pcs₁ = pcs₂

theorem sameProduct {m n : Memory} {a : Args} (he : Entry m a)
    (hm : ∀ p, spec.readable m a p → ¬spec.secret m a p → m p = n p) :
    product m a = product n a := by
  have eq {p d size : Nat} (hf : Fits p size) (h : d + 8 ≤ size)
      (region : ∀ q, Within p size q → spec.readable m a q) :
      u64At m (p+d) = u64At n (p+d) := by
    apply GetMaxPayloadGasLimit.u64At_congr
    intro i hi
    apply hm _ (region _ ?_) (fun h => h)
    unfold Fits at hf
    unfold Within
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega

  have t := eq he.totalFit (d := 0) (by decide) (fun _ h => Or.inl h)
  have b := eq he.percentFit (d := 0) (by decide) (fun _ h => Or.inr h)
  unfold product weight
  rw [show u64At m a.total = u64At n a.total from t,
      show u64At m a.percent = u64At n a.percent from b]

end Lantern.Reference.CommitteeFraction
