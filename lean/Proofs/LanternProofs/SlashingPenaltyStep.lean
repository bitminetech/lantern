import LanternProofs.SlashingPenaltyArithmetic

namespace Lantern.Proofs.ProcessSlashings

open Lantern.Models Lantern.Contract
open Lantern.Reference Lantern.Reference.ProcessSlashings
open EthLib.Consensus (Validator processSlashings getTotalActiveBalance getCurrentEpoch)
open EthLib.Consensus (TransitionError AccessorError getBalance getValidatorAt decreaseBalance
  liftArith liftAccessor applySlashingPenalty applySlashingPenaltyElectra slashingsSum)
open EthLib.Base.Uint64 (toNat_saturatingSub ofNatChecked addChecked mulChecked divChecked)
open GetEligibleValidatorIndices (toEthLibPreset item)

set_option maxRecDepth 3500
set_option maxHeartbeats 2600000

variable {xs ys : Array UInt64} {err : Nat}
variable {m b c : Memory} {a : Args} {s : Pre a} {p n i j k : Nat}


theorem mult (x y : UInt64) {n : Nat} (eq : x.toNat*y.toNat = n) :
    mulChecked x y = if n < 2^64 then .ok (UInt64.ofNat n) else .error .overflow := by
  rw [mulChecked,eq]
  split
  · rw [← eq,UInt64.ofNat_mul,UInt64.ofNat_toNat,UInt64.ofNat_toNat]
  · rfl

def one (a : Args) (s : Pre a) (i : Nat) :=
  if modern a.fork then applySlashingPenaltyElectra s (UInt64.ofNat (rate a)) i
  else applySlashingPenalty s (UInt64.ofNat (stake a)) (UInt64.ofNat (rate a)) i

instance (a : Args) (i : Nat) : Decidable (valid a i) := by unfold valid;infer_instance

def finish (a : Args) (s : Pre a) (i : Nat) :=
  if valid a i then
    liftAccessor (decreaseBalance s (UInt64.ofNat i) (UInt64.ofNat (penalty a i)))
  else Except.error (TransitionError.accessor (.arith .overflow))

theorem checkedDue (eq : (getCurrentEpoch s).toNat = current a) :
    addChecked (getCurrentEpoch s) ((toEthLibPreset a.preset).EPOCHS_PER_SLASHINGS_VECTOR / 2) =
      .ok (UInt64.ofNat (due a)) := by
  have val : (getCurrentEpoch s).toNat + ((toEthLibPreset a.preset).EPOCHS_PER_SLASHINGS_VECTOR / 2).toNat = due a := by
    rw [eq,UInt64.toNat_div,windowEq];rfl
  rw [addChecked,val,ite_eq_left (dueLt a)]
  apply congrArg Except.ok
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_add,val,Nat.mod_eq_of_lt (dueLt a),UInt64.toNat_ofNat_of_lt' (dueLt a)]

private theorem guardAnd (p q : Prop) [Decidable p] [Decidable q] {α : Type} (x y : α) :
    (if p ∧ q then x else y) = (if p then (if q then x else y) else y) := by
  by_cases h : p <;> simp [h]

private theorem sameTest {p : Prop} [Decidable p] {α : Type} {x y z : α} (e : x = y) :
    (if p then x else z) = (if p then y else z) := by rw [e]

theorem step0 (h : modern a.fork = true) (he : Entry m a) (ok : safe a) (hi : i < a.validators)
    (hv : s.validators.data = a.items) (eq : (getCurrentEpoch s).toNat = current a) :
    one a s i = if selected a i then finish a s i else .ok s := by
  have ix := ofIndex (Nat.lt_trans hi (validatorsLt he))
  have ep : UInt64.ofNat (due a) = (item (registry a) i).withdrawableEpoch ↔
      due a = (item (registry a) i).withdrawableEpoch.toNat := by
    rw [← UInt64.toNat_inj,UInt64.toNat_ofNat_of_lt' (dueLt a)]
  have l := UInt64.toNat_ofNat_of_lt' (rateLt ok)
  have amt : ((item (registry a) i).effectiveBalance / 1000000000).toNat *
      (UInt64.ofNat (rate a)).toNat = product a i := by
    rw [UInt64.toNat_div,l];rfl
  have gate : (if selected a i then finish a s i else Except.ok s) =
      (if (item (registry a) i).slashed then
        if UInt64.ofNat (due a) = (item (registry a) i).withdrawableEpoch then finish a s i else .ok s
       else .ok s) := by
    simp only [ep,selectedEq,guardAnd]
  rw [gate]
  rw [one,ite_eq_left h]
  have amount := mult _ _ ((Nat.mul_comm ..).trans amt)
  simp only [applySlashingPenaltyElectra,getRow hi hv,checkedDue eq,incEq,amount,ix,
    liftAccessor,liftArith,bind,Except.bind,Except.mapError,pure,Except.pure]
  apply sameTest
  apply sameTest
  have vv : valid a i ↔ product a i < 2^64 := by simp only [valid,penalty,h,ite_true,and_self]
  unfold finish
  by_cases fit : product a i < 2^64
  · rw [ite_eq_left fit,ite_eq_left (vv.mpr fit),penalty,ite_eq_left h]; rfl
  · rw [ite_eq_right fit,ite_eq_right (mt vv.mp fit)]

theorem step1 (h : ¬modern a.fork = true) (he : Entry m a) (ok : safe a) (hi : i < a.validators)
    (hv : s.validators.data = a.items) (eq : (getCurrentEpoch s).toNat = current a) :
    one a s i = if selected a i then finish a s i else .ok s := by
  have ix := ofIndex (Nat.lt_trans hi (validatorsLt he))
  have ep : UInt64.ofNat (due a) = (item (registry a) i).withdrawableEpoch ↔
      due a = (item (registry a) i).withdrawableEpoch.toNat := by
    rw [← UInt64.toNat_inj,UInt64.toNat_ofNat_of_lt' (dueLt a)]
  have l := UInt64.toNat_ofNat_of_lt' (rateLt ok)
  have amt : ((item (registry a) i).effectiveBalance / 1000000000).toNat *
      (UInt64.ofNat (rate a)).toNat = product a i := by
    rw [UInt64.toNat_div,l];rfl
  have gate : (if selected a i then finish a s i else Except.ok s) =
      (if (item (registry a) i).slashed then
        if UInt64.ofNat (due a) = (item (registry a) i).withdrawableEpoch then finish a s i else .ok s
       else .ok s) := by
    simp only [ep,selectedEq,guardAnd]
  rw [gate]
  rw [one,ite_eq_right h]

  have amount := mult _ _ amt
  have second (hf : product a i < 2^64) : ((UInt64.ofNat (product a i)) / (UInt64.ofNat (stake a))).toNat *
      (1000000000 : UInt64).toNat = penalty a i := by
    rw [UInt64.toNat_div,UInt64.toNat_ofNat_of_lt' (stakeLt ok),penalty,ite_eq_right h]
    have := hf
    rw [UInt64.toNat_ofNat_of_lt' this]
    rfl
  by_cases fit : product a i < 2^64
  · rw [ite_eq_left fit] at amount
    have next := mult _ _ (second fit)
    by_cases chk : penalty a i < 2^64
    · rw [ite_eq_left chk] at next
      rw [finish,ite_eq_left (show valid a i from ⟨fit,chk⟩)]
      simp only [applySlashingPenalty,getRow hi hv,checkedDue eq,incEq,amount,next,ix,
        liftAccessor,liftArith,bind,Except.bind,Except.mapError,pure,Except.pure]
    · rw [ite_eq_right chk] at next
      rw [finish,ite_eq_right (show ¬valid a i from fun v => chk v.2)]
      simp only [applySlashingPenalty,getRow hi hv,checkedDue eq,incEq,amount,next,
        liftAccessor,liftArith,bind,Except.bind,Except.mapError,pure,Except.pure]
  · rw [ite_eq_right fit] at amount
    rw [finish,ite_eq_right (show ¬valid a i from fun v => fit v.1)]
    simp only [applySlashingPenalty,getRow hi hv,checkedDue eq,incEq,amount,
      liftAccessor,liftArith,bind,Except.bind,Except.mapError,pure,Except.pure]

theorem step (he : Entry m a) (ok : safe a) (hi : i < a.validators)
    (hv : s.validators.data = a.items) (eq : (getCurrentEpoch s).toNat = current a) :
    one a s i = if selected a i then finish a s i else .ok s := by
  by_cases h : modern a.fork = true
  · exact step0 h he ok hi hv eq
  · exact step1 h he ok hi hv eq

end Lantern.Proofs.ProcessSlashings
