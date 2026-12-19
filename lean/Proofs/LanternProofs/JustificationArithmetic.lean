import LanternReference.WeighJustificationAndFinalization

namespace Lantern.Proofs.WeighJustificationAndFinalization

open Lantern.Models Lantern.Contract
open Lantern.Reference Lantern.Reference.WeighJustificationAndFinalization
open EthLib.Consensus (Checkpoint weighJustificationAndFinalization justifyCheckpoint
  getCurrentEpoch getPreviousEpoch finalizes shiftJustificationBits liftAccessor liftArith
  getBlockRoot getBlockRootAtSlot readCircular computeStartSlotAtEpoch)
open EthLib.Base.Uint64 (mulChecked addChecked saturatingSub)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {m b c : Memory} {a : Args} {p n i j k : Nat}


def firstSlot (a : Args) (e : Nat) := e * slots a
def index (a : Args) (e : Nat) := firstSlot a e % history a
def selected (a : Args) (e : Nat) : Checkpoint :=
  ⟨e.toUInt64,digest (a.roots (index a e))⟩

theorem params (a : Args) :
    (slots a = 32 ∧ history a = 8192) ∨ (slots a = 8 ∧ history a = 64) := by
  unfold slots history
  cases a.preset <;> decide

theorem epochBound (a : Args) : current a + 1 < 2^64 := by
  have lim := a.slot.toNat_lt
  unfold current
  rcases params a with ⟨h,_⟩ | ⟨h,_⟩ <;> rw [h] <;> omega

theorem firstBound (lo : previous a ≤ n) (hi : n ≤ current a) :
    firstSlot a n ≤ a.slot.toNat ∧ a.slot.toNat ≤ firstSlot a n + history a := by
  unfold previous at lo
  unfold current at lo hi
  unfold firstSlot
  rcases params a with ⟨h,k⟩ | ⟨h,k⟩ <;> rw [h,k] <;> rw [h] at lo hi <;> omega

theorem firstLt (lo : previous a ≤ n) (hi : n ≤ current a) :
    firstSlot a n < 2^64 :=
  Nat.lt_of_le_of_lt (firstBound lo hi).1 a.slot.toNat_lt

theorem nat64 (h : n < 2^64) : n.toUInt64.toNat = n := by
  change (UInt64.ofNat n).toNat = n
  simp [Nat.mod_eq_of_lt h]

theorem mulNat (x y : UInt64) (h : x.toNat*y.toNat < 2^64) :
    (x*y).toNat = x.toNat*y.toNat := by
  rw [UInt64.toNat_mul,Nat.mod_eq_of_lt h]

theorem addNat (x y : UInt64) (h : x.toNat+y.toNat < 2^64) :
    (x+y).toNat = x.toNat+y.toNat := by
  rw [UInt64.toNat_add,Nat.mod_eq_of_lt h]

theorem nowEpoch (a : Args) : getCurrentEpoch (initial a) = (current a).toUInt64 := by
  apply UInt64.toNat_inj.mp
  rw [nat64 (by have := epochBound a;omega)]
  change (a.slot / (GetIndexForNewBuilder.toEthLibPreset a.preset).SLOTS_PER_EPOCH).toNat = _
  rw [UInt64.toNat_div];rfl

theorem priorEpoch (a : Args) : getPreviousEpoch (initial a) = (previous a).toUInt64 := by
  rw [getPreviousEpoch,nowEpoch,saturatingSub]
  have h := epochBound a
  have hc := nat64 (show current a < 2^64 by omega)
  apply UInt64.toNat_inj.mp
  rw [nat64 (by unfold previous;omega)]
  unfold previous
  split <;> rename_i hx <;> rw [UInt64.lt_iff_toNat_lt,hc,show (1:UInt64).toNat = 1 from rfl] at hx
  · rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le,hc];change 1 ≤ _;omega),hc];rfl
  · change 0 = _;omega

theorem hist (a : Args) :
    (GetIndexForNewBuilder.toEthLibPreset a.preset).SLOTS_PER_HISTORICAL_ROOT.toNat = history a := by
  unfold history
  cases a.preset <;> rfl

theorem atEpoch (lo : previous a ≤ n) (hi : n ≤ current a) :
    getBlockRoot (initial a) n.toUInt64 =
      if a.slot.toNat ≤ firstSlot a n then .error (.slotOutOfRange (firstSlot a n).toUInt64 a.slot)
      else if 2^64 ≤ firstSlot a n + history a then .error (.arith .overflow)
      else .ok (selected a n).root := by
  have bound := firstLt lo hi
  have ne : (GetIndexForNewBuilder.toEthLibPreset a.preset).SLOTS_PER_HISTORICAL_ROOT ≠ 0 := by
    cases a.preset <;> decide
  have start : computeStartSlotAtEpoch (GetIndexForNewBuilder.toEthLibPreset a.preset) n.toUInt64 =
      .ok (firstSlot a n).toUInt64 := by
    have mul : n.toUInt64.toNat * (GetIndexForNewBuilder.toEthLibPreset a.preset).SLOTS_PER_EPOCH.toNat < 2^64 := by
      rw [nat64 (by have := epochBound a;omega)]
      exact bound
    rw [computeStartSlotAtEpoch,mulChecked,ite_eq_left mul]
    congr 1
    apply UInt64.toNat_inj.mp
    rw [mulNat _ _ mul,nat64 bound,nat64 (by have := epochBound a;omega)]
    rfl
  rw [getBlockRoot,start]
  simp only [liftArith,Except.mapError,bind,Except.bind]
  rw [getBlockRootAtSlot]
  have slot : (initial a).slot = a.slot := rfl
  rw [slot]
  have x := nat64 bound
  by_cases h : a.slot.toNat ≤ firstSlot a n
  · have no : ¬(firstSlot a n).toUInt64 < a.slot := by rw [UInt64.lt_iff_toNat_lt,x];omega
    simp only [h,no,↓reduceIte,bind,Except.bind,throw,MonadExceptOf.throw,pure,Except.pure]
    rfl
  have lt : (firstSlot a n).toUInt64 < a.slot := by rw [UInt64.lt_iff_toNat_lt,x];omega
  simp only [h,lt,↓reduceIte,bind,Except.bind,pure,Except.pure]
  have limit : (firstSlot a n).toUInt64.toNat + (GetIndexForNewBuilder.toEthLibPreset a.preset).SLOTS_PER_HISTORICAL_ROOT.toNat = firstSlot a n + history a := by rw [x,hist]
  rw [addChecked,limit]
  by_cases ok : firstSlot a n + history a < 2^64
  · have good : a.slot ≤ (firstSlot a n).toUInt64 + (GetIndexForNewBuilder.toEthLibPreset a.preset).SLOTS_PER_HISTORICAL_ROOT := by
      apply UInt64.le_iff_toNat_le.mpr
      rw [addNat _ _ (by rw [x,hist];exact ok),x,hist]
      exact (firstBound lo hi).2
    simp only [ok, Nat.not_le_of_lt ok, ↓reduceIte,liftArith,Except.mapError,bind,Except.bind,good,
      pure,Except.pure,readCircular,ne,↓reduceDIte]
    simp [initial,EthLib.Serialization.Ssz.RootedVector.ofVector,UInt64.toNat_mod,x,selected,index,hist]
  · simp only [ok,Nat.le_of_not_lt ok,↓reduceIte,liftArith,Except.mapError,bind,Except.bind]

end Lantern.Proofs.WeighJustificationAndFinalization
