import LanternProofs.ConsolidationsFold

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


theorem agreement (he : Entry m a) (hist : Pass a 0 a.balances k ys err) :
    Agreement a k ys err := by
  intro s hs
  have lt : (getCurrentEpoch s).toNat + (1 : UInt64).toNat < 2^64 := by
    rw [nowEq hs]
    exact followingLt a
  have h : (getCurrentEpoch s + 1).toNat = following a := by
    rw [UInt64.toNat_add,Nat.mod_eq_of_lt lt,nowEq hs]
    rfl
  have w := walk he hist he.size hs.items hs.balances _ h
  rw [rest,List.drop_zero,← hs.queue] at w
  unfold WalkResult at w
  unfold processPendingConsolidations
  rw [addChecked,ite_eq_left lt]
  simp only [liftAccessor,liftArith,Except.mapError,bind,Except.bind,pure,Except.pure]
  split
  · rename_i good
    rw [ite_eq_left good,Nat.sub_zero] at w
    obtain ⟨bs,same,ok⟩ := w
    rw [ok]
    refine ⟨bs,_,same,?_,rfl⟩
    exact congrArg (fun q => q.extract k) hs.queue
  · rename_i bad
    rw [ite_eq_right bad] at w
    rw [w]
    exact ⟨_,rfl⟩

theorem passExists (a : Args) (xs : Array UInt64) (fuel : i+n = a.count) :
    ∃ k ys err, Pass a i xs k ys err := by
  induction n generalizing i xs with
  | zero =>
    rw [show i = a.count by omega]
    exact ⟨_,_,_,.done⟩
  | succ n ih =>
    have hi : i < a.count := by omega
    cases sl : slashed a i with
    | true =>
      obtain ⟨_,_,_,tail⟩ := ih (i:=i+1) xs (by omega)
      exact ⟨_,_,_,.skip hi sl tail⟩
    | false =>
      by_cases waitFor : following a < withdraw a i
      · exact ⟨_,_,_,.stop hi sl waitFor⟩
      have due := Nat.le_of_not_lt waitFor
      by_cases eq : src a i = dst a i
      · obtain ⟨_,_,_,tail⟩ := ih (i:=i+1) xs (by omega)
        exact ⟨_,_,_,.same hi sl due eq tail⟩
      by_cases ok : credit a i xs < 2^64
      · obtain ⟨_,_,_,tail⟩ := ih (i:=i+1) (transferred a i xs) (by omega)
        exact ⟨_,_,_,.move hi sl due eq ok tail⟩
      exact ⟨_,_,_,.overflow hi sl due eq (Nat.le_of_not_lt ok)⟩

end Lantern.Proofs.ProcessPendingConsolidations
