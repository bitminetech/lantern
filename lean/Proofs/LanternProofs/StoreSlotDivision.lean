import LanternReference.AppStoreSlot

/-! The unsigned restoring-division rounds used by the slot calculation. -/
namespace Lantern.Proofs.StoreSlotDivision

abbrev Word := BitVec 64

structure Registers where
  shifting : Word
  remainder : Word
  quotient : Word
  deriving DecidableEq, Repr

def trial (s : Registers) : Word :=
  s.remainder + s.remainder + (s.shifting >>> (63 : Nat))

def round (d : Word) (s : Registers) : Registers :=
  let r := trial s
  let q := s.quotient + s.quotient
  if r < d then ⟨s.shifting + s.shifting, r, q⟩
  else ⟨s.shifting + s.shifting, r - d, q + 1⟩

def rounds (d : Word) (s : Registers) : Nat → Registers
  | 0 => s
  | k + 1 => rounds d (round d s) k

/-- The consumed prefix of the numerator is represented as the usual quotient
    and remainder. The shifted word puts the unconsumed bits at the top. -/
structure Invariant (n d : Word) (left : Nat) (s : Registers) : Prop where
  shifting : s.shifting.toNat = (n.toNat % 2^left) * 2^(64-left)
  decomposition : n.toNat / 2^left = d.toNat * s.quotient.toNat + s.remainder.toNat
  remainder : s.remainder.toNat < d.toNat

theorem initial (n d : Word) (positive : 0 < d.toNat) :
    Invariant n d 64 ⟨n, 0, 0⟩ := by
  have hn := n.isLt
  constructor
  · simp [Nat.mod_eq_of_lt hn]
  · simp [Nat.div_eq_of_lt hn]
  · exact positive

private theorem prefixBound (n : Word) (k : Nat) (hk : k ≤ 64) :
    n.toNat / 2^k < 2^(64-k) := by
  rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide)), Nat.pow_sub_mul_pow _ hk]
  exact n.isLt

private theorem nextBit {n d : Word} {k : Nat} {s : Registers}
    (h : Invariant n d (k+1) s) (hk : k < 64) :
    (s.shifting >>> (63 : Nat)).toNat = (n.toNat / 2^k) % 2 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, h.shifting]
  have ex : 64 - (k + 1) + k = 63 := by omega
  have he : 2^(64 - (k + 1)) * 2^k = (2 : Nat)^63 := by rw [← Nat.pow_add, ex]
  rw [← he, Nat.mul_comm (2^(64 - (k+1))) (2^k),
    Nat.mul_div_mul_right _ _ (Nat.pow_pos (by decide)), Nat.pow_succ,
    Nat.mod_mul_right_div_self]

private theorem nextShift {n d : Word} {k : Nat} {s : Registers}
    (h : Invariant n d (k+1) s) (hk : k < 64) :
    (s.shifting + s.shifting).toNat = (n.toNat % 2^k) * 2^(64-k) := by
  rw [BitVec.toNat_add, h.shifting, ← Nat.add_mul, ← Nat.two_mul,
    Nat.mul_comm 2, Nat.mul_assoc, Nat.mul_comm 2 (2^(64-(k+1))), ← Nat.pow_succ]
  have ex : (64 - (k + 1)).succ = 64 - k := by omega
  rw [ex, ← Nat.pow_sub_mul_pow 2 (Nat.le_of_lt hk),
    Nat.mul_comm (2^(64-k)) (2^k), Nat.mul_mod_mul_right, Nat.pow_succ,
    Nat.mod_mul_right_mod]

theorem step {n d : Word} {k : Nat} {s : Registers}
    (h : Invariant n d (k+1) s) (hk : k < 64) :
    Invariant n d k (round d s) := by
  let b := (s.shifting >>> (63 : Nat)).toNat
  let r := s.remainder.toNat
  let q := s.quotient.toNat
  let v := d.toNat
  let p := n.toNat / 2^k
  have bv : b = p % 2 := nextBit h hk
  have bBound : b < 2 := bv ▸ Nat.mod_lt _ (by decide)
  have positive : 0 < v := Nat.zero_lt_of_lt h.remainder
  have residual : r < v := h.remainder
  have pHalf : p / 2 = v * q + r := by
    dsimp only [p]
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ]
    exact h.decomposition
  have pSplit : p = v * (q + q) + (r + r + b) := by
    have total := Nat.div_add_mod p 2
    rw [pHalf, ← bv, Nat.mul_add, Nat.two_mul] at total
    rw [Nat.mul_add]
    omega
  have pFits : p < 2^64 := Nat.lt_of_le_of_lt (Nat.div_le_self ..) n.isLt
  have qLe : q ≤ v * q := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right q positive
  have qDbl : q + q + 1 < 2^64 := by
    have bound := prefixBound n (k+1) (by omega)
    have exp : 64 - (k + 1) ≤ 63 := by omega
    have pow : (2 : Nat)^(64-(k+1)) ≤ 2^63 := Nat.pow_le_pow_right (by decide) exp
    have qFits : q < 2^63 := by
      rw [h.decomposition] at bound
      change v * q + r < 2^(64-(k+1)) at bound
      omega
    omega
  have rFits : r + r + b < 2^64 := by omega
  have re : (trial s).toNat = r + r + b := by
    unfold trial
    rw [BitVec.toNat_add_of_lt, BitVec.toNat_add_of_lt]
    · change r + r < 2^64
      omega
    · rw [BitVec.toNat_add_of_lt]
      · exact rFits
      · change r + r < 2^64
        omega
  have qu : (s.quotient + s.quotient).toNat = q + q :=
    BitVec.toNat_add_of_lt (by change q + q < 2^64; omega)
  have sh := nextShift h hk
  by_cases branch : trial s < d
  · have test : r + r + b < v := by
      change (trial s).toNat < v at branch
      rwa [re] at branch
    unfold round
    simp only [ite_eq_left branch]
    exact ⟨sh, by rw [qu, re]; exact pSplit, by rw [re]; exact test⟩
  · have test : v ≤ r + r + b := by
      change ¬ (trial s).toNat < v at branch
      rw [re] at branch
      omega
    have lt : r + r + b - v < v := by omega
    have sub : (trial s - d).toNat = r + r + b - v := by
      rw [BitVec.toNat_sub_of_le (by change v ≤ (trial s).toNat; rwa [re]), re]
    have inc : (s.quotient + s.quotient + 1).toNat = q + q + 1 := by
      rw [BitVec.toNat_add_of_lt]
      · rw [qu]; rfl
      · rw [qu]; exact qDbl
    unfold round
    simp only [ite_eq_right branch]
    have expand : v * (q + q + 1) = v * (q + q) + v := by simp [Nat.mul_add]
    exact ⟨sh, by rw [inc, sub, expand]; omega, by rw [sub]; exact lt⟩

theorem iterate {n d : Word} {left : Nat} {s : Registers} (h : Invariant n d left s)
    (bound : left ≤ 64) : Invariant n d 0 (rounds d s left) := by
  induction left generalizing s with
  | zero => exact h
  | succ k ih => exact ih (step h (by omega)) (by omega)

theorem quotient (n d : Word) (hd : 0 < d.toNat) :
    (rounds d ⟨n, 0, 0⟩ 64).quotient.toNat = n.toNat / d.toNat := by
  have h := iterate (initial n d hd) (by decide)
  have split : n.toNat = d.toNat * (rounds d ⟨n, 0, 0⟩ 64).quotient.toNat +
      (rounds d ⟨n, 0, 0⟩ 64).remainder.toNat := by simpa using h.decomposition
  conv => rhs; rw [split, Nat.add_comm, Nat.add_mul_div_left _ _ hd,
    Nat.div_eq_of_lt h.remainder, Nat.zero_add]

end Lantern.Proofs.StoreSlotDivision
