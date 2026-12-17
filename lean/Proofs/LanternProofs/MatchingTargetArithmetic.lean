import LanternProofs.GetMatchingTargetAttestations

namespace Lantern.Reference.GetMatchingTargetAttestations

open Lantern.Contract Lantern.Models

set_option maxHeartbeats 800000

variable {a : Args} {m f : Memory} {i k : Nat}

private theorem bv64_and_mask_mod (n k : Nat) (_hn : n < 2 ^ 64) (_hk : k ≤ 64) :
    BitVec.ofNat 64 n &&& BitVec.ofNat 64 (2 ^ k - 1) = BitVec.ofNat 64 (n % 2 ^ k) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and,
    Nat.testBit_mod_two_pow]

  by_cases hik : i < k
  · have htb : (2 ^ k - 1).testBit i = true := by
      rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true hik
    simp [hik, htb]
  · have htb : (2 ^ k - 1).testBit i = false := by
      rw [Nat.testBit_two_pow_sub_one]; simp [hik]
    simp [hik, htb]


theorem masked (ok : Recent a) :
    addr (first a) &&& addr (hist a-1) = addr (first a % hist a) := by
  rw [(sizes a).1]
  apply bv64_and_mask_mod
  · exact (recent ok).2.2
  · cases shape a <;> decide

theorem scaledSlot (a : Args) : addr a.query.toNat <<< log2SlotsPerEpoch (shape a) = addr (first a) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.mod_eq_of_lt a.query.toNat_lt];rfl

theorem rootShift (a : Args) : addr (first a % hist a) <<< 5 = addr (32*(first a % hist a)) := by
  have := sizes a
  have := Nat.mod_lt (first a) (sizes a).2.1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show first a % hist a < 2^64 by omega),Nat.shiftLeft_eq,
    Nat.mul_comm 32];rfl

def sum (a : Args) := (first a+hist a)%2^64

theorem sum_eq (a : Args) : addr (first a) + addr (hist a) = addr (sum a) := by
  rw [← BitVec.ofNat_add]
  apply BitVec.eq_of_toNat_eq
  simp [sum]

theorem sum_lt (a : Args) : sum a < 2^64 := Nat.mod_lt _ (by decide)

theorem carry (ok : Recent a) : sum a < first a ↔ ¬first a+hist a < 2^64 := by
  have := recent ok
  have := sizes a
  unfold sum
  by_cases small : first a+hist a < 2^64
  · rw [Nat.mod_eq_of_lt small];omega
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)];omega

theorem sameInput (he : Entry m a)
    (eq : ∀ p, Within a.state a.extent p → m p = f p) (hi : i < a.count) (hk : k ≤ 24) :
    left m a i k = left f a i k ∧ right m a k = right f a k := by
  have hb := he.bounds
  have := he.range hi
  have := rootRange he
  unfold left right targetAt
  constructor <;> apply readCongr <;> intro j hj <;> apply eq <;>
    unfold Within <;> rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] <;> omega

theorem sameUsed (he : Entry m a) (eq : ∀ p, Within a.state a.extent p → m p = f p)
    (hi : i ≤ a.count) : used m a i = used f a i := by
  unfold used indices
  refine congrArg List.length ?_
  apply List.filter_congr
  intro j hj
  have h {k : Nat} := sameInput (k := k) he eq (Nat.lt_of_lt_of_le (List.mem_range.mp hj) hi)
  unfold selected
  rw [(h (by decide : 0 ≤ 24)).1,(h (by decide : 0 ≤ 24)).2,
    (h (by decide : 8 ≤ 24)).1,(h (by decide : 8 ≤ 24)).2,
    (h (by decide : 16 ≤ 24)).1,(h (by decide : 16 ≤ 24)).2,
    (h (by decide : 24 ≤ 24)).1,(h (by decide : 24 ≤ 24)).2]

end Lantern.Reference.GetMatchingTargetAttestations
