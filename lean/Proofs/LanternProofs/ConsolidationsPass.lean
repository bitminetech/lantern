import LanternProofs.ConsolidationsBalances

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


def rest (a : Args) (i : Nat) := a.queue.toList.drop i

theorem splitQueue (hi : i < a.count) :
    rest a i = request a i :: rest a (i+1) := by
  have h : i < a.queue.size := hi
  have h' : i < a.queue.toList.length := by simpa using h
  unfold rest request
  rw [List.drop_eq_getElem_cons h',Array.getElem?_eq_getElem h,Array.getElem_toList]
  rfl

theorem range {k : Nat} (h : Pass a i xs k ys err) : i ≤ k ∧ k ≤ a.count := by
  induction h <;> omega

def WalkResult (s : Pre a) (i k : Nat) (ys : Array UInt64) (err : Nat) (z : Except TransitionError (Pre a × Nat)) :=
  if err = 0 then ∃ bs : Balances a, bs.data = ys ∧ z = .ok ({ s with balances := bs },k-i)
  else z = .error (.accessor (.arith .overflow))

def again (z : Except TransitionError (Pre a × Nat)) : Except TransitionError (Pre a × Nat) := do
  let (s,count) ← z
  return (s,count+1)

theorem followed {z : Except TransitionError (Pre a × Nat)} {bs : Balances a}
    (lt : i < k) (h : WalkResult (a:=a) { s with balances := bs } (i+1) k ys err z) :
    WalkResult (a:=a) s i k ys err (again (a:=a) z) := by
  unfold WalkResult at *
  split
  · rename_i eq
    rw [ite_eq_left eq] at h
    obtain ⟨bs',b,rfl⟩ := h
    exact ⟨bs',b,by rw [show k-i = k-(i+1)+1 by omega];rfl⟩
  · rename_i ne
    rw [ite_eq_right ne] at h
    rw [h]
    rfl

theorem doneStep (eq : s.balances.data = xs) :
    WalkResult (a:=a) s i i xs 0 (.ok (s,0)) := by
  unfold WalkResult
  rw [ite_eq_left rfl,Nat.sub_self]
  exact ⟨_,eq,rfl⟩

theorem step (he : Entry m a) (hi : i < a.count) (size : xs.size = a.validators)
    (hv : s.validators.data = a.items) (hb : s.balances.data = xs)
    (ep : UInt64) (next : ep.toNat = following a) :
    passPendingConsolidations ep s (rest a i) =
    if slashed a i then again (a:=a) (passPendingConsolidations ep s (rest a (i+1)))
    else if following a < withdraw a i then .ok (s,0)
    else (do
      let d ← liftAccessor (decreaseBalance s (request a i).sourceIndex (amount a i xs))
      let t ← liftAccessor (increaseBalance d (request a i).targetIndex (amount a i xs))
      again (a:=a) (passPendingConsolidations ep t (rest a (i+1)))) := by
  have lt : (request a i).sourceIndex.toNat < xs.size := by rw [size];exact (he.indices i hi).1
  rw [splitQueue hi,passPendingConsolidations,getRow he hi hv]
  simp only [liftAccessor,Except.mapError,bind,Except.bind,pure,Except.pure]
  unfold slashed withdraw again amount src
  simp only [UInt64.lt_iff_toNat_lt,next,lookup hb _ lt,bind,Except.bind,pure,Except.pure]

end Lantern.Proofs.ProcessPendingConsolidations
