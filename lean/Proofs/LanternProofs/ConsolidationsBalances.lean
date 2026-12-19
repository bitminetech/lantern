import LanternProofs.ConsolidationsBounds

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


def amount (a : Args) (i : Nat) (xs : Array UInt64) :=
  min (xs[src a i]?.getD 0) (item (registry a) (src a i)).effectiveBalance

def charged (a : Args) (i : Nat) (xs : Array UInt64) :=
  xs.setIfInBounds (src a i) (UInt64.ofNat (debit a i xs))

theorem lower (he : Entry m a) (hi : i < a.count) (size : xs.size = a.validators)
    (eq : s.balances.data = xs) :
    ∃ bs : Balances a,
      decreaseBalance s (request a i).sourceIndex (amount a i xs) = .ok { s with balances := bs } ∧
      bs.data = charged a i xs := by
  have lt : (request a i).sourceIndex.toNat < xs.size := by rw [size];exact (he.indices i hi).1
  have val : EthLib.Base.Uint64.saturatingSub (xs[src a i]?.getD 0) (amount a i xs) =
      UInt64.ofNat (debit a i xs) := by
    rw [← UInt64.toNat_inj,toNat_saturatingSub,UInt64.toNat_ofNat_of_lt' (debitLt ..)]
    unfold amount
    rw [moveAmt];rfl
  obtain ⟨bs,ok,h⟩ := stateSet eq _ (UInt64.ofNat (debit a i xs)) lt
  refine ⟨bs,?_,h⟩
  unfold decreaseBalance
  rw [lookup eq _ lt]
  change s.setBalance _ (EthLib.Base.Uint64.saturatingSub (xs[src a i]?.getD 0) (amount a i xs)) = _
  rw [val,ok]

theorem raiseOk {u v : UInt64} (eq : s.balances.data = xs)
    (lt : u.toNat < xs.size) (ok : bal xs u.toNat + v.toNat < 2^64) :
    ∃ bs : Balances a, increaseBalance s u v = .ok { s with balances := bs } ∧
      bs.data = xs.setIfInBounds u.toNat (UInt64.ofNat (bal xs u.toNat + v.toNat)) := by
  obtain ⟨bs,set,h⟩ := stateSet eq _ (UInt64.ofNat (bal xs u.toNat + v.toNat)) lt
  refine ⟨bs,?_,h⟩
  have value : xs[u.toNat]?.getD 0 + v = UInt64.ofNat (bal xs u.toNat + v.toNat) := by
    rw [← UInt64.toNat_inj,UInt64.toNat_add,UInt64.toNat_ofNat_of_lt' ok]
    exact Nat.mod_eq_of_lt ok
  unfold increaseBalance
  rw [lookup eq _ lt]
  simp only [bind,Except.bind,addChecked,ite_eq_left (show (xs[u.toNat]?.getD 0).toNat+v.toNat < 2^64 from ok),
    liftArith,Except.mapError,value,set]

theorem raiseBad {u v : UInt64} (eq : s.balances.data = xs)
    (lt : u.toNat < xs.size) (bad : 2^64 ≤ bal xs u.toNat + v.toNat) :
    increaseBalance s u v = .error (.arith .overflow) := by
  unfold increaseBalance
  rw [lookup eq _ lt]
  simp only [bind,Except.bind,addChecked,ite_eq_right (show ¬(xs[u.toNat]?.getD 0).toNat+v.toNat < 2^64 from Nat.not_lt.mpr bad),
    liftArith,Except.mapError]

theorem restore (a : Args) (i : Nat) (xs : Array UInt64) (lt : src a i < xs.size) :
    bal (charged a i xs) (src a i) + (amount a i xs).toNat = bal xs (src a i) := by
  unfold amount
  rw [moveAmt]
  have read : bal (charged a i xs) (src a i) = debit a i xs := by
    simp [bal,charged,lt,UInt64.toNat_ofNat_of_lt' (debitLt ..)]
  rw [read,debit,Nat.sub_add_cancel (movedLe ..)]

theorem other (ne : src a i ≠ dst a i) :
    bal (charged a i xs) (dst a i) + (amount a i xs).toNat = credit a i xs := by
  unfold amount
  rw [moveAmt,credit]
  simp [bal,charged,ne]

theorem cancel (lt : src a i < xs.size) :
    (charged a i xs).setIfInBounds (src a i) (UInt64.ofNat (bal xs (src a i))) = xs := by
  apply Array.ext (by simp [charged])
  intro j hj hj'
  by_cases eq : src a i = j
  · subst j
    simp [bal,charged,lt]
  · apply Option.some.inj
    rw [← Array.getElem?_eq_getElem hj,← Array.getElem?_eq_getElem hj']
    simp [charged,eq]

end Lantern.Proofs.ProcessPendingConsolidations
