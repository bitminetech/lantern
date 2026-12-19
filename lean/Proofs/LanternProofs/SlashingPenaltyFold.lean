import LanternProofs.SlashingPenaltyStep

namespace Lantern.Proofs.ProcessSlashings

open Lantern.Models Lantern.Contract
open Lantern.Reference Lantern.Reference.ProcessSlashings
open EthLib.Consensus (Validator processSlashings getTotalActiveBalance getCurrentEpoch)
open EthLib.Consensus (TransitionError AccessorError getBalance getValidatorAt decreaseBalance
  liftArith liftAccessor applySlashingPenalty applySlashingPenaltyElectra slashingsSum)
open EthLib.Base.Uint64 (toNat_saturatingSub ofNatChecked addChecked mulChecked divChecked)
open GetEligibleValidatorIndices (toEthLibPreset item)

set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {xs ys : Array UInt64} {err : Nat}
variable {m b c : Memory} {a : Args} {s : Pre a} {p n i j k : Nat}


def rest (a : Args) (i : Nat) := (List.range a.validators).drop i

theorem nextIndex (hi : i < a.validators) : rest a i = i :: rest a (i+1) := by
  exact List.drop_eq_getElem_cons (by simpa using hi : i < (List.range a.validators).length) |>.trans
    (by simp [rest])

def Output (a : Args) (s : Pre a) (ys : Array UInt64) (err : Nat)
    (v : Except TransitionError (Pre a)) :=
  if err = 0 then ∃ bs : Balances a, bs.data = ys ∧ v = .ok { s with balances := bs }
  else v = .error (.accessor (.arith .overflow))

theorem fold (he : Entry m a) (ok : safe a) (pass : Pass a i xs ys err)
    (size : xs.size = a.validators) (hv : s.validators.data = a.items)
    (hb : s.balances.data = xs) (eq : (getCurrentEpoch s).toNat = current a) :
    Output a s ys err ((rest a i).foldlM (one a) s) := by
  induction pass generalizing s with
  | done =>
    rw [show rest a a.validators = [] by simp [rest],List.foldlM_nil]
    exact ⟨s.balances,hb,rfl⟩
  | skip hi no tail ih =>
    rw [nextIndex hi,List.foldlM_cons,step he ok hi hv eq,ite_eq_right (by simp [no])]
    exact ih size hv hb eq
  | @charge i xs ys err hi yes good tail ih =>
    obtain ⟨bs,dec,updated⟩ := lower hb (by rw [size];exact hi) (Nat.lt_trans hi (validatorsLt he))
      (UInt64.toNat_ofNat_of_lt' good.2)
    rw [nextIndex hi,List.foldlM_cons,step he ok hi hv eq,ite_eq_left yes,finish,ite_eq_left good,dec]
    have next := ih (s:={s with balances := bs}) (by rw [debit,Array.size_setIfInBounds,size]) hv updated eq
    exact next
  | overflow hi yes bad =>
    rw [nextIndex hi,List.foldlM_cons,step he ok hi hv eq,ite_eq_left yes,finish,ite_eq_right bad]
    rfl

theorem sumChecked (xs : List UInt64) (acc : UInt64)
    (length : xs.length = n) (eq : ∀ j, (hj : j < xs.length) → xs[j] = a.slashes (i+j)) :
    xs.foldlM addChecked acc =
      if acc.toNat + recent a n i < 2^64 then .ok (UInt64.ofNat (acc.toNat + recent a n i))
      else .error .overflow := by
  subst n
  induction xs generalizing i acc with
  | nil =>
    rw [List.foldlM_nil,List.length_nil,recent,Nat.add_zero,ite_eq_left acc.toNat_lt,UInt64.ofNat_toNat]
    rfl
  | cons x xs ih =>
    have xeq : x = a.slashes i := eq 0 (by simp)
    have tail : ∀ j, (hj : j < xs.length) → xs[j] = a.slashes (i+1+j) := by
      intro j hj
      rw [show i+1+j = i+(j+1) by omega]
      exact eq (j+1) (by simpa)
    rw [List.foldlM_cons,addChecked,List.length_cons,recent,xeq,← Nat.add_assoc]
    split
    next h =>
      simp only [bind,Except.bind]
      rw [ih _ tail,UInt64.toNat_add,Nat.mod_eq_of_lt h]
    next h =>
      rw [ite_eq_right (by omega : ¬acc.toNat + (a.slashes i).toNat + recent a xs.length (i+1) < 2^64)]
      rfl

theorem recentEq (hs : Matches a s) :
    slashingsSum s = if raw a < 2^64 then .ok (UInt64.ofNat (raw a))
      else .error (.accessor (.arith .overflow)) := by
  have len : s.slashings.elements.toList.length = window a.preset := by
    simpa only [Vector.length_toList] using windowEq a
  have h := sumChecked (a:=a) (i:=0) s.slashings.elements.toList 0 len (by
    intro j hj
    rw [Nat.zero_add,Vector.getElem_toList]
    exact hs.slashes ⟨j,by rwa [Vector.length_toList] at hj⟩)
  rw [UInt64.toNat_zero,Nat.zero_add] at h
  unfold slashingsSum
  rw [h]
  unfold raw
  split <;> rfl

end Lantern.Proofs.ProcessSlashings
