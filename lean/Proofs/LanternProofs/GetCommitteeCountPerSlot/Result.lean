import LanternProofs.GetCommitteeCountPerSlot.Iteration

namespace Lantern.Reference.GetCommitteeCountPerSlot
open Lantern.Models

def divided (p : Preset) (n : Nat) := addr n >>> divisorShift p
def capped (p : Preset) (n : Nat) :=
  if (divided p n).toNat < maximum p then divided p n else addr (maximum p)

theorem maximum_lt (p : Preset) : maximum p < 2^64 := by cases p <;> decide
theorem maximumNat (p : Preset) : (addr (maximum p)).toNat = maximum p :=
  Nat.mod_eq_of_lt (maximum_lt p)

theorem cappedNat (p : Preset) (n : Nat) : (capped p n).toNat =
    if (divided p n).toNat < maximum p then (divided p n).toNat else maximum p := by
  unfold capped
  split
  · rfl
  · exact maximumNat p

theorem capResult {m : Memory} {a : Args} {n : Nat} (ok : Completed m a n) :
    (if capped a.preset n = 0 then (1 : Address) else capped a.preset n) = addr (answer m a) := by
  have h := clamp a.preset n ok.bound
  change (if (if (divided a.preset n).toNat < maximum a.preset then (divided a.preset n).toNat
      else maximum a.preset) = 0 then 1 else (if (divided a.preset n).toNat < maximum a.preset then (divided a.preset n).toNat
        else maximum a.preset)) = countOf a.preset n at h
  rw [← cappedNat,← ok.correct] at h
  rw [← h]
  generalize capped a.preset n = x
  by_cases hx : x = 0
  · subst x;rfl
  · rw [ite_eq_right hx,ite_eq_right (show x.toNat ≠ 0 by bv_omega)]
    simp [addr]

end Lantern.Reference.GetCommitteeCountPerSlot
