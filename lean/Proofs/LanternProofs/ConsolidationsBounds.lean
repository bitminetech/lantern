import LanternReference.ProcessPendingConsolidations
import LanternProofs.GetEligibleValidatorIndices
import LanternProofs.GetBuilderWithdrawals

namespace Lantern.Proofs.ProcessPendingConsolidations

open Lantern.Models Lantern.Contract
open Lantern.Reference Lantern.Reference.ProcessPendingConsolidations
open EthLib.Consensus (Validator PendingConsolidation TransitionError AccessorError getCurrentEpoch
  getBalance getValidator decreaseBalance increaseBalance liftArith liftAccessor
  passPendingConsolidations processPendingConsolidations)
open EthLib.Base.Uint64 (toNat_saturatingSub ofNatChecked addChecked subChecked)
open GetEligibleValidatorIndices (item)

set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {m b c : Memory} {a : Args} {s : Pre a} {xs ys : Array UInt64} {err : Nat} {p n i j k : Nat}

theorem validatorsLt (he : Entry m a) : a.validators < 2^64 := he.validators.num
theorem currentLt (a : Args) : current a < 2^64 := (GetEligibleValidatorIndices.EpochBounds (registry a)).1

theorem nowEq (hs : Matches a s) : (getCurrentEpoch s).toNat = current a := by
  unfold getCurrentEpoch EthLib.Consensus.computeEpochAtSlot
  rw [hs.slot,UInt64.toNat_div]
  change a.slot.toNat / (GetEligibleValidatorIndices.toEthLibPreset a.preset).SLOTS_PER_EPOCH.toNat =
    a.slot.toNat >>> GetEligibleValidatorIndices.log2SlotsPerEpoch a.preset
  rw [Nat.shiftRight_eq_div_pow]
  cases a.preset <;> rfl

theorem followingLt (a : Args) : following a < 2^64 := by
  have h : current a ≤ (2^64-1) / 8 := by
    have h := a.slot.toNat_lt
    unfold current GetEligibleValidatorIndices.current GetEligibleValidatorIndices.shape registry
    cases a.preset <;> change a.slot.toNat >>> _ ≤ _ <;> rw [Nat.shiftRight_eq_div_pow]
    · change a.slot.toNat / 32 ≤ _
      omega
    · change a.slot.toNat / 8 ≤ _
      omega
  unfold following
  omega


theorem countLt (he : Entry m a) : a.count < 2^64 := by
  rw [← he.pendingCount]
  exact GetIndexForNewBuilder.u64At_lt _ _

theorem modePreset (a : Args) : a.mode.preset = a.preset := by
  unfold Args.mode
  cases a.preset <;> cases a.fork <;> rfl

theorem balLt (xs : Array UInt64) (j : Nat) : bal xs j < 2^64 :=
  (xs[j]?.getD 0).toNat_lt

theorem srcLt (a : Args) (i : Nat) : src a i < 2^64 := (request a i).sourceIndex.toNat_lt
theorem dstLt (a : Args) (i : Nat) : dst a i < 2^64 := (request a i).targetIndex.toNat_lt
theorem effLt (a : Args) (i : Nat) : effective a i < 2^64 :=
  (item (registry a) (src a i)).effectiveBalance.toNat_lt
theorem withdrawLt (a : Args) (i : Nat) : withdraw a i < 2^64 :=
  (item (registry a) (src a i)).withdrawableEpoch.toNat_lt

theorem movedLe (a : Args) (i : Nat) (xs : Array UInt64) : moved a i xs ≤ bal xs (src a i) :=
  Nat.min_le_left _ _
theorem movedLt (a : Args) (i : Nat) (xs : Array UInt64) : moved a i xs < 2^64 :=
  Nat.lt_of_le_of_lt (movedLe ..) (balLt ..)
theorem debitLt (a : Args) (i : Nat) (xs : Array UInt64) : debit a i xs < 2^64 :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) (balLt ..)

theorem sizeTransfer (a : Args) (i : Nat) (xs : Array UInt64) :
    (transferred a i xs).size = xs.size := by simp [transferred]

theorem getRow (he : Entry m a) (hi : i < a.count) (eq : s.validators.data = a.items) :
    getValidator s (request a i).sourceIndex = .ok (item (registry a) (src a i)) := by
  have lt : src a i < a.items.size := (he.indices i hi).1
  unfold getValidator
  rw [eq]
  change (match a.items[src a i]? with
          | some x => Except.ok x
          | none => Except.error _) = .ok (a.items[src a i]?.getD _)
  rw [Array.getElem?_eq_getElem lt]
  rfl

theorem lookup (eq : s.balances.data = xs) (u : UInt64) (hi : u.toNat < xs.size) :
    getBalance s u = .ok (xs[u.toNat]?.getD 0) := by
  unfold getBalance
  rw [eq,Array.getElem?_eq_getElem hi]
  rfl

theorem moveAmt (a : Args) (i : Nat) (xs : Array UInt64) :
    (min (xs[src a i]?.getD 0) (item (registry a) (src a i)).effectiveBalance).toNat = moved a i xs := by
  unfold moved bal effective
  simp only [UInt64.min_def,Nat.min_def,UInt64.le_iff_toNat_le]
  split <;> rfl

theorem stateSet (eq : s.balances.data = xs) (u v : UInt64) (hi : u.toNat < xs.size) :
    ∃ bs : Balances a, s.setBalance u v = .ok { s with balances := bs } ∧
      bs.data = xs.setIfInBounds u.toNat v := by
  have lt : u.toNat < s.balances.data.size := by rw [eq];exact hi
  unfold EthLib.Consensus.BeaconState.setBalance
  rw [dite_eq_left lt]
  refine ⟨_,rfl,?_⟩
  change s.balances.data.set u.toNat v lt = _
  simp [Array.setIfInBounds,hi,eq]

end Lantern.Proofs.ProcessPendingConsolidations
