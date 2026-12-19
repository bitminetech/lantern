import LanternProofs.SlashingPenaltyFold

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


theorem capped (ok : safe a) :
    min (UInt64.ofNat (scaled a)) (UInt64.ofNat (stake a)) = UInt64.ofNat (adjusted a) := by
  simp only [UInt64.min_def, adjusted, Nat.min_def, UInt64.le_iff_toNat_le,
    UInt64.toNat_ofNat_of_lt' ok.2,UInt64.toNat_ofNat_of_lt' (stakeLt ok)]
  split <;> rfl

theorem capLt (ok : safe a) : adjusted a < 2^64 :=
  Nat.lt_of_le_of_lt (Nat.min_le_left ..) ok.2

theorem quotient (ok : safe a) (later : modern a.fork = true) :
    (do
      let n ← divChecked (UInt64.ofNat (stake a)) 1000000000
      divChecked (UInt64.ofNat (adjusted a)) n) = .ok (UInt64.ofNat (rate a)) := by
  have count : ((UInt64.ofNat (stake a))/1000000000).toNat = stake a / 1000000000 := by
    rw [UInt64.toNat_div,UInt64.toNat_ofNat_of_lt' (stakeLt ok)];rfl
  have nz : UInt64.ofNat (stake a) / 1000000000 ≠ 0 := by
    rw [Ne,← UInt64.toNat_inj,count,UInt64.toNat_zero]
    unfold stake
    omega
  simp only [divChecked,ite_eq_right (by decide : (1000000000 : UInt64) ≠ 0),
    bind,Except.bind,ite_eq_right nz]
  apply congrArg Except.ok
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_div,count,UInt64.toNat_ofNat_of_lt' (capLt ok),
    UInt64.toNat_ofNat_of_lt' (rateLt ok),rate,ite_eq_left later]

theorem scaleEq (le : raw a < 2^64) :
    mulChecked (UInt64.ofNat (raw a))
      (EthLib.Consensus.parameters (toEthLibPreset a.preset) (forkToEthLib a.fork)).PROPORTIONAL_SLASHING_MULTIPLIER =
      if scaled a < 2^64 then .ok (UInt64.ofNat (scaled a)) else .error .overflow :=
  mult _ _ (by rw [UInt64.toNat_ofNat_of_lt' le,factorEq];rfl)

theorem success (he : Entry m a) (hs : Matches a s) (ok : safe a) :
    processSlashings s = (rest a 0).foldlM (one a) s := by
  have rlt := Nat.lt_of_le_of_lt (rawLe a) ok.2
  have v := stakeEq he hs
  have w := recentEq hs
  have z := scaleEq rlt
  rw [ite_eq_right (Nat.not_le.mpr ok.1)] at v
  rw [ite_eq_left rlt] at w
  rw [ite_eq_left ok.2] at z
  simp only [processSlashings,v,w,z,liftAccessor,liftArith,Except.mapError,bind,Except.bind,
    hs.items,rest,List.drop_zero,capped ok,incEq]
  by_cases later : modern a.fork = true
  · rw [ite_eq_left ((modernEq a).mp later)]
    rw [show one a = (fun s i => applySlashingPenaltyElectra s (UInt64.ofNat (rate a)) i) by
      funext s i;rw [one,ite_eq_left later]]
    have d := quotient ok later
    simp only [bind,Except.bind] at d
    rw [d]
    rfl
  · rw [ite_eq_right (mt (modernEq a).mpr later)]
    have rx : rate a = adjusted a := ite_eq_right later
    rw [show one a = (fun s i => applySlashingPenalty s (UInt64.ofNat (stake a)) (UInt64.ofNat (adjusted a)) i) by
      funext s i;rw [one,ite_eq_right later,rx]]
    rfl

theorem fail (he : Entry m a) (hs : Matches a s) (bad : ¬safe a) :
    processSlashings s = .error (.accessor (.arith .overflow)) ∨
    processSlashings s = .error (.accessor (.balanceOverflow (total a))) := by
  rw [processSlashings,stakeEq he hs]
  by_cases act : 2^64 ≤ total a
  · rw [ite_eq_left act]
    exact Or.inr rfl
  left
  rw [ite_eq_right act]
  have val : ¬scaled a < 2^64 := fun lt => bad ⟨Nat.lt_of_not_ge act,lt⟩
  by_cases lim : raw a < 2^64
  · have z := scaleEq lim
    rw [ite_eq_right val] at z
    simp only [recentEq hs,ite_eq_left lim,z,liftAccessor,liftArith,Except.mapError,bind,Except.bind]
  · simp only [recentEq hs,ite_eq_right lim,liftAccessor,Except.mapError,bind,Except.bind]

theorem agreement (he : Entry m a)
    (pass : (safe a ∧ Pass a 0 a.balances ys err) ∨ (¬safe a ∧ ys = a.balances ∧ err = 4)) :
    Agreement a ys err := by
  intro s hs
  rcases pass with ⟨ok,steps⟩ | ⟨bad,rfl,rfl⟩
  · rw [success he hs ok]
    have h := fold he ok steps he.size hs.items hs.balances (epochEq hs)
    unfold Output at h
    split at h
    next eq => rw [ite_eq_left eq];exact h
    next ne => rw [ite_eq_right ne];exact Or.inl ⟨_,h⟩
  · rw [ite_eq_right (by decide : (4 : Nat) ≠ 0)]
    exact (fail he hs bad).imp_left (fun h => ⟨_,h⟩)

end Lantern.Proofs.ProcessSlashings
