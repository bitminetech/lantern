import LanternProofs.AddValidatorToRegistry.Finish
import LanternProofs.ForkDataRoot
import LanternProofs.AddBuilderToRegistry

namespace Lantern.Reference.AddValidatorToRegistry

open Lantern.Contract Lantern.Models
open ForkDataRoot (Wrote)
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
variable {m b c f : Memory} {a : Args} {i j k p n q : Nat}


def failed (a : Args) : Nat → Prop
  | 0 => 2^shift a.fork ≤ a.count
  | 1 => (a.bal-a.val)/128 ≤ a.count
  | 2 => (a.prev-a.bal)/8 ≤ a.count
  | 3 => a.fork = .phase0
  | 4 => a.curr-a.prev ≤ a.count
  | 5 => a.scores-a.curr ≤ a.count
  | 6 => (a.stop-a.scores)/8 ≤ a.count
  | _ => False
instance (a : Args) (i : Nat) : Decidable (failed a i) := by
  unfold failed;split <;> infer_instance

def gate (a : Args) : Nat := if a.fork = .phase0 then 0 else 1

theorem fitIff (he : Entry m a) : sufficient a ↔
    ¬failed a 0 ∧ ¬failed a 1 ∧ ¬failed a 2 ∧
    (flags a → ¬failed a 4 ∧ ¬failed a 5 ∧ ¬failed a 6) := by
  have := bounds he
  by_cases hf : flags a
  · have := extraBounds he hf
    simp only [sufficient,basic,extended,failed,hf,true_implies]
    omega
  · simp only [sufficient,basic,extended,failed,hf,false_implies,and_true]
    omega

theorem plusAddr (x y z : Nat) (eq : x+y = z) :
    addr x + addr y = addr z := by rw [← BitVec.ofNat_add,eq]

theorem minusAddr {x y : Nat} (le : y ≤ x) : addr x - addr y = addr (x-y) := by
  have h : x-y+y = x := by omega
  exact (congrArg (fun v => v - addr y) (plusAddr _ _ _ h).symm).trans (BitVec.add_sub_cancel _ _)

theorem divAddr {x : Nat} (k : Nat) (lt : x < 2^64) :
    addr x >>> k = addr (x/2^k) := by
  have d := Nat.lt_of_le_of_lt (Nat.div_le_self x (2^k)) lt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt lt,Nat.mod_eq_of_lt d,Nat.shiftRight_eq_div_pow]

theorem timesAddr (x k : Nat) : addr x <<< k = addr (x * 2^k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.shiftLeft_eq]
  exact Nat.mod_mul_mod _ _ _

theorem limitTest (he : Entry m a) :
    (addr a.count >>> shift a.fork) ≠ 0 ↔ failed a 0 := by
  rw [divAddr _ he.countLt,Ne,← BitVec.toNat_inj,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self ..) he.countLt)]
  change a.count / 2^shift a.fork ≠ 0 ↔ _
  simp only [failed]
  unfold shift
  split <;> omega

theorem gateTest (a : Args) : addr (gate a) = 0 ↔ failed a 3 := by
  simp only [gate,failed];split <;> simp_all <;> decide

theorem ltAddr {x : Nat} (lt : x < 2^64) : (addr x).toNat = x := by
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt lt]

end Lantern.Reference.AddValidatorToRegistry
