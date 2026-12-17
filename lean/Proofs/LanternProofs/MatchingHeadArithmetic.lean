import LanternProofs.GetMatchingHeadAttestations

namespace Lantern.Reference.GetMatchingHeadAttestations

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



theorem slotLt (m : Memory) (a : Args) (i : Nat) : slot m a i < 2^64 := GetCurrentEpoch.u64At_lt ..

theorem maskedSlot (m : Memory) (a : Args) (i : Nat) :
    addr (slot m a i) &&& addr (hist a-1) = addr (slot m a i % hist a) := by
  rw [(sizes a).1]
  exact bv64_and_mask_mod _ _ (slotLt ..) (by cases shape a <;> decide)

theorem blockShift (m : Memory) (a : Args) (i : Nat) : addr (slot m a i % hist a) <<< 5 = addr (32*(slot m a i % hist a)) := by
  have := sizes a
  have := Nat.mod_lt (slot m a i) (sizes a).2.1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show slot m a i % hist a < 2^64 by omega),Nat.shiftLeft_eq,
    Nat.mul_comm 32];rfl

def window (m : Memory) (a : Args) (i : Nat) := (slot m a i+hist a)%2^64

theorem window_eq (m : Memory) (a : Args) (i : Nat) : addr (slot m a i) + addr (hist a) = addr (window m a i) := by
  rw [← BitVec.ofNat_add]
  apply BitVec.eq_of_toNat_eq
  simp [window]

theorem window_lt (m : Memory) (a : Args) (i : Nat) : window m a i < 2^64 := Nat.mod_lt _ (by decide)

theorem slotCarry (m : Memory) (a : Args) (i : Nat) : window m a i < slot m a i ↔ ¬slot m a i+hist a < 2^64 := by
  have := slotLt m a i
  have := sizes a
  unfold window
  by_cases small : slot m a i+hist a < 2^64
  · rw [Nat.mod_eq_of_lt small];omega
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)];omega


theorem sameSlot (he : Entry m a)
    (eq : ∀ p, Within a.state a.extent p → m p = f p) (hi : i < a.count) :
    slot m a i = slot f a i := by
  have hb := he.bounds
  have := he.range hi
  apply readCongr
  intro j hj
  apply eq
  unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega

theorem sameBlock (he : Entry m a)
    (eq : ∀ p, Within a.state a.extent p → m p = f p) (hi : i < a.count) :
    blockAt m a i = blockAt f a i := by
  unfold blockAt;rw [sameSlot he eq hi]

theorem sameHead (he : Entry m a)
    (eq : ∀ p, Within a.state a.extent p → m p = f p) (hi : i < a.count) (hk : k ≤ 24) :
    beacon m a i k = beacon f a i k ∧ blockWord m a i k = blockWord f a i k := by
  have hb := he.bounds
  have := he.range hi
  have := blockRange he i
  unfold beacon blockWord;rw [← sameBlock he eq hi]
  constructor <;> apply readCongr <;> intro j hj <;> apply eq <;>
    unfold Within <;> rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] <;> omega

theorem sameUsed (he : Entry m a) (eq : ∀ p, Within a.state a.extent p → m p = f p)
    (hi : i ≤ a.count) : used m a i = used f a i := by
  unfold used indices
  refine congrArg List.length ?_
  apply List.filter_congr
  intro j hj
  have h {k : Nat} := sameInput (k := k) he eq (Nat.lt_of_lt_of_le (List.mem_range.mp hj) hi)
  have b {k : Nat} := sameHead (k := k) he eq (Nat.lt_of_lt_of_le (List.mem_range.mp hj) hi)
  unfold selected targetMatch GetMatchingTargetAttestations.selected headMatch
  rw [(h (by decide : 0 ≤ 24)).1,(h (by decide : 0 ≤ 24)).2,
    (h (by decide : 8 ≤ 24)).1,(h (by decide : 8 ≤ 24)).2,
    (h (by decide : 16 ≤ 24)).1,(h (by decide : 16 ≤ 24)).2,
    (h (by decide : 24 ≤ 24)).1,(h (by decide : 24 ≤ 24)).2]

  rw [(b (by decide : 0 ≤ 24)).1,(b (by decide : 0 ≤ 24)).2,
    (b (by decide : 8 ≤ 24)).1,(b (by decide : 8 ≤ 24)).2,
    (b (by decide : 16 ≤ 24)).1,(b (by decide : 16 ≤ 24)).2,
    (b (by decide : 24 ≤ 24)).1,(b (by decide : 24 ≤ 24)).2]

end Lantern.Reference.GetMatchingHeadAttestations
