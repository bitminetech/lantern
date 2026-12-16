import LanternProofs.X86_64.BuilderPaymentQuorum.Frame

namespace Lantern.Proofs.X86_64.BuilderPaymentQuorum

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.BuilderPaymentQuorum
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem


variable {k : Preset} {e d : Contract.Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : Cpu}


open GetTotalActiveBalance in
def calleeReads (e : Contract.Env) (m : Memory) (a : GetTotalActiveBalance.Args) :=
  (((⟨false, addr (a.state + 48), 8⟩ ::
    ⟨false, addr a.scratch, 8⟩ ::
    ⟨false, addr (a.state + validatorsCountOffset a.preset), 8⟩ ::
    ⟨false, addr (a.state + validatorsOffset a.preset), 8⟩ ::
    (if scratchSize m a < requiredScratchSize m a then [] else
      lantern_get_total_active_balance.loopReads m a 0 (checkedVisits m a 0 0 (validatorsCount m a)))).flatMap DataAccess.addresses).filter
    fun p => !decide (stack e p) && !decide (code e p))

open GetTotalActiveBalance in
theorem readsEq {b : GetTotalActiveBalance.Args} (inp : Lantern.Reference.BalanceCall.Inputs m n b) :
    calleeReads e m b = calleeReads e n b := by
  have ad (i : Nat) : validatorAddr m b i = validatorAddr n b i := by
    have off := inp.offset
    unfold validatorsPartOffset at off
    unfold validatorAddr validatorAddrAt
    rw [off]
  have lr : ∀ len i, i + len ≤ validatorsCount m b →
      lantern_get_total_active_balance.loopReads m b i len = lantern_get_total_active_balance.loopReads n b i len := by
    intro len
    induction len with
    | zero => intros; rfl
    | succ len ih =>
      intro i hl
      have hi : i < validatorsCount m b := by omega
      simp only [lantern_get_total_active_balance.loopReads,lantern_get_total_active_balance.iterReads,ad,inp.epoch,inp.activation i hi,
        inp.exitEpoch i hi,ih (i+1) (by omega)]
  unfold calleeReads
  rw [inp.scratch,inp.required,lr _ 0 (by simpa using checkedVisits_le m b 0 0 _),inp.visits]

open GetTotalActiveBalance
private theorem addr_toNat_of_lt {a : Nat} (ha : a < 2 ^ 64) : (addr a).toNat = a := by
  simp [addr, Nat.mod_eq_of_lt ha]

private theorem within_of_add_of_le {base len off n j : Nat}
    (hfit : Fits base len) (hle : off + n ≤ len) (hj : j < n) :
    Within base len (addr (base + off) + BitVec.ofNat 64 j) := by
  unfold Fits at hfit
  rw [addr_add_nat (base + off) j (by omega)]
  unfold Within
  rw [addr_toNat_of_lt (by omega)]
  omega

private theorem validators_offset_fits (p : Preset) :
    validatorsOffset p + 8 ≤ beaconStateMinBytes p := by
  cases p <;> decide

private theorem validators_count_offset_fits (p : Preset) :
    validatorsCountOffset p + 8 ≤ beaconStateMinBytes p := by
  cases p <;> decide

private theorem slot_offset_fits (p : Preset) :
    48 + 8 ≤ beaconStateMinBytes p := by
  cases p <;> decide


theorem readsValid (e : Contract.Env) (m : Memory) (a : GetTotalActiveBalance.Args)
    (hentry : GetTotalActiveBalance.entry m a) (p : Val) (hp : p ∈ calleeReads e m a) :
    GetTotalActiveBalance.readable m a p := by
  have hfit_scr8 : Fits a.scratch 8 := by
    obtain ⟨_, h8, hfit⟩ := hentry.2.2.2.2.2.1
    unfold Fits at hfit ⊢; omega
  unfold calleeReads at hp
  simp only [List.mem_filter, List.mem_flatMap, DataAccess.addresses, List.mem_map, List.mem_range] at hp
  rcases hp with ⟨⟨d, hd, j, hj, rfl⟩, _⟩
  simp only [List.mem_cons] at hd
  rcases hd with rfl | rfl | rfl | rfl | hd
  · exact Or.inl (within_of_add_of_le hentry.2.1 (slot_offset_fits a.preset) hj)
  · exact Or.inr (Or.inr (by simpa using within_of_add_of_le (off := 0) (n := 8) hfit_scr8 (by decide) hj))
  · exact Or.inl (within_of_add_of_le hentry.2.1 (validators_count_offset_fits a.preset) hj)
  · exact Or.inl (within_of_add_of_le hentry.2.1 (validators_offset_fits a.preset) hj)
  · by_cases hsmall : scratchSize m a < requiredScratchSize m a
    · simp [hsmall] at hd
    · simp only [hsmall, ↓reduceIte] at hd
      have hl := lantern_get_total_active_balance.loopReads_within m a hentry.2.2.2.2.1 (checkedVisits m a 0 0 (validatorsCount m a)) 0 (by simpa using checkedVisits_le m a 0 0 _) d hd j hj
      exact hl

end Lantern.Proofs.X86_64.BuilderPaymentQuorum
