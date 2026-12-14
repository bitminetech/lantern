import EthLib.Base.Uint64
import EthLib.Base.Proofs.Uint64
import LanternReference.Common

/-!
EthLib-backed reference, Newton-iteration correctness/termination proofs, and
ISA-independent `Lantern.Contract.Spec` for `lantern_integer_squareroot`
(`docs/reference/helpers.md`, `Role: L1`).

Computes `EthLib.Base.Uint64.integerSquareroot n` (`floor(sqrt(n))`), handling
`n = 2^64 - 1` directly (`4294967295`) and running Newton's method for `n < 2^64 - 1`.
-/
namespace Lantern.Reference.IntegerSquareroot

open Lantern.Reference
open Lantern.Contract
open Lantern.Models

/-- ABI arguments for `lantern_integer_squareroot(n, out)`. -/
structure Args where
  n : Nat
  out : Nat
  deriving DecidableEq, Repr

/-- EthLib reference value for `lantern_integer_squareroot`. -/
def ref (nVal : Nat) : Nat :=
  (EthLib.Base.Uint64.integerSquareroot (UInt64.ofNat nVal)).toNat

theorem ref_eq_sqrt (nVal : Nat) (h : nVal < 2 ^ 64) :
    ref nVal = nVal.sqrt := by
  unfold ref
  rw [EthLib.Base.Uint64.toNat_integerSquareroot, UInt64.toNat_ofNat_of_lt' h]

theorem ref_lt (nVal : Nat) (h : nVal < 2 ^ 64) :
    ref nVal < 2 ^ 64 := by
  rw [ref_eq_sqrt nVal h]
  have hle : nVal.sqrt ≤ nVal := by
    have hsq := Nat.sqrt_le nVal
    rcases Nat.eq_zero_or_pos nVal.sqrt with hz | hp
    · omega
    · exact Nat.le_trans (Nat.le_mul_of_pos_right _ hp) hsq
  exact Nat.lt_of_le_of_lt hle h

theorem ref_max : ref (2 ^ 64 - 1) = 4294967295 := by
  unfold ref
  change (EthLib.Base.Uint64.integerSquareroot 18446744073709551615).toNat = 4294967295
  rw [EthLib.Base.Uint64.integerSquareroot_max]
  rfl

/-- ABI pointer arguments in signature order. -/
def argList (a : Args) : List Nat := [a.n, a.out]

/-- Documented stack bound per ISA (`docs/reference/helpers.md`). -/
def stackBytes : Isa → Nat
  | .x86_64 => 8
  | .arm64 => 0
  | .riscv64 => 0

/-- ISA-independent contract for `lantern_integer_squareroot`. -/
def spec : Spec Args where
  name := "lantern_integer_squareroot"
  entry _ a :=
    a.n % 8 = 0 ∧ a.out % 8 = 0 ∧
    Fits a.n 8 ∧ Fits a.out 8 ∧ Apart a.n 8 a.out 8
  readable _ a p := bytes a.n 8 p
  writable _ a p := bytes a.out 8 p
  state _ _ _ := False
  resourceFootprint _ _ _ := False
  result m a status m' :=
    status = Status.OK ∧ HoldsU64 m' a.out (ref (u64At m a.n))
  sufficient _ _ := True
  secret _ _ _ := False
  callees := []
  effects _ _ _ effs := effs = []
  stackBound isa _ _ := stackBytes isa

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a s m' _ _ hres
  rw [hres.1]
  decide

theorem readLE_lt (m : Memory) (a : Nat) : ∀ w, readLE m a w < 256 ^ w
  | 0 => by simp [readLE]
  | w + 1 => by
    have h1 := readLE_lt m (a + 1) w
    have h2 : (byteAt m a).toNat < 256 := (m (addr a)).isLt
    simp only [readLE, Nat.pow_succ]
    omega

theorem u64At_lt (m : Memory) (a : Nat) : u64At m a < 2 ^ 64 := by
  have h := readLE_lt m a 8
  have e : (256 : Nat) ^ 8 = 2 ^ 64 := by decide
  rwa [e] at h

/-! ## Shared Newton-Iteration Reference & Bounds -/

def newtonStep (n x : Nat) : Nat := (x + n / x) / 2

def newtonRun (n x y : Nat) : Nat :=
  if _ : y < x then newtonRun n y (newtonStep n y) else x
termination_by x

def newtonCount (n x y : Nat) : Nat :=
  if _ : y < x then 1 + newtonCount n y (newtonStep n y) else 0
termination_by x

theorem sqrt_pos_of_pos {n : Nat} (hn : 1 ≤ n) : 1 ≤ n.sqrt := by
  rcases Nat.eq_zero_or_pos n.sqrt with hz | hp
  · have hlt : n < (n.sqrt + 1) * (n.sqrt + 1) := Nat.lt_succ_sqrt n
    rw [hz] at hlt
    omega
  · exact hp

theorem le_sqrt_of_sq_le {n x : Nat} (hsq : x * x ≤ n) : x ≤ n.sqrt := by
  rcases Nat.lt_or_ge n.sqrt x with hgt | hle
  · have hle1 : n.sqrt + 1 ≤ x := hgt
    have hmul : (n.sqrt + 1) * (n.sqrt + 1) ≤ x * x := Nat.mul_le_mul hle1 hle1
    have hlt : n < (n.sqrt + 1) * (n.sqrt + 1) := Nat.lt_succ_sqrt n
    omega
  · exact hle

theorem sqrt_le_self (n : Nat) : n.sqrt ≤ n := by
  have hsq := Nat.sqrt_le n
  rcases Nat.eq_zero_or_pos n.sqrt with hz | hp
  · omega
  · exact Nat.le_trans (Nat.le_mul_of_pos_right _ hp) hsq

theorem sqrt_le_succ_div_two (n : Nat) : n.sqrt ≤ (n + 1) / 2 := by
  rcases (by omega : n = 0 ∨ 1 ≤ n) with rfl | hn1
  · decide
  · by_cases h2 : 2 ≤ n.sqrt
    · have hle : 2 * n.sqrt ≤ n.sqrt * n.sqrt := Nat.mul_le_mul_right _ h2
      have hsq : n.sqrt * n.sqrt ≤ n := Nat.sqrt_le n
      omega
    · have h1 : n.sqrt ≤ 1 := by omega
      omega

private theorem two_mul_le_sq_add_sq (a b : Nat) : 2 * (a * b) ≤ a * a + b * b := by
  rcases Nat.le_total a b with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have h1 : (a + d) * (a + d) = a * a + a * d + d * a + d * d := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
    have h2 : a * (a + d) = a * a + a * d := Nat.mul_add a a d
    have h3 : d * a = a * d := Nat.mul_comm d a
    omega
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have h1 : (b + d) * (b + d) = b * b + b * d + d * b + d * d := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
    have h2 : (b + d) * b = b * b + d * b := Nat.add_mul b d b
    have h3 : d * b = b * d := Nat.mul_comm d b
    omega

theorem newtonStep_ge_sqrt (n x : Nat) (hx : 1 ≤ x) : n.sqrt ≤ newtonStep n x := by
  unfold newtonStep
  suffices h : 2 * n.sqrt ≤ x + n / x by omega
  rcases Nat.lt_or_ge (x + n / x) (2 * n.sqrt) with hlt | hge
  · have hle : x + n / x + 1 ≤ 2 * n.sqrt := hlt
    have hmul1 : x * (x + n / x + 1) ≤ x * (2 * n.sqrt) := Nat.mul_le_mul_left x hle
    have hdiv : n < x * (n / x) + x := by
      have hdm := Nat.div_add_mod n x
      have hmod := Nat.mod_lt n hx
      omega
    have hsq : n.sqrt * n.sqrt ≤ n := Nat.sqrt_le n
    have hexp : x * (x + n / x + 1) = x * x + x * (n / x) + x := by
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
    have h2xr : x * (2 * n.sqrt) = 2 * (x * n.sqrt) := by
      rw [← Nat.mul_assoc, Nat.mul_comm x 2, Nat.mul_assoc]
    have hsq2 := two_mul_le_sq_add_sq x n.sqrt
    rw [hexp, h2xr] at hmul1
    omega
  · exact hge

theorem newtonStep_le_avg_sqrt (n x : Nat) (hx : n.sqrt < x) :
    newtonStep n x ≤ (x + n.sqrt) / 2 := by
  unfold newtonStep
  have hlt : n < (n.sqrt + 1) * (n.sqrt + 1) := Nat.lt_succ_sqrt n
  have hmul : n < x * (n.sqrt + 1) := by
    have h1 : (n.sqrt + 1) * (n.sqrt + 1) ≤ (n.sqrt + 1) * x := Nat.mul_le_mul_left _ hx
    have h2 : (n.sqrt + 1) * x = x * (n.sqrt + 1) := Nat.mul_comm _ _
    omega
  have hdiv : n / x < n.sqrt + 1 := Nat.div_lt_of_lt_mul hmul
  omega

theorem newtonStep_add_lt (n x : Nat) (hn : n < 2 ^ 64 - 1)
    (hx_lo : n.sqrt ≤ x) (hx_hi : x ≤ 2 ^ 63 - 1) (hx_pos : 1 ≤ x) :
    x + n / x < 2 ^ 64 := by
  by_cases hr0 : n.sqrt = 0
  · have hn0 : n = 0 := by
      have hlt : n < (n.sqrt + 1) * (n.sqrt + 1) := Nat.lt_succ_sqrt n
      rw [hr0] at hlt
      omega
    subst hn0
    simp only [Nat.zero_div, Nat.add_zero]
    omega
  · have hrpos : 0 < n.sqrt := Nat.pos_of_ne_zero hr0
    have hdiv1 : n / x ≤ n / n.sqrt := Nat.div_le_div_left hx_lo hrpos
    have hlt : n < (n.sqrt + 1) * (n.sqrt + 1) := Nat.lt_succ_sqrt n
    have h_exp : (n.sqrt + 1) * (n.sqrt + 1) = n.sqrt * n.sqrt + (n.sqrt + n.sqrt) + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
    have h_mul : (n.sqrt + 2) * n.sqrt = n.sqrt * n.sqrt + (n.sqrt + n.sqrt) := by
      rw [Nat.add_mul, Nat.two_mul]
    have hn_le : n ≤ (n.sqrt + 2) * n.sqrt := by omega
    rw [Nat.mul_comm] at hn_le
    have hdiv2 : n / n.sqrt ≤ n.sqrt + 2 := Nat.div_le_of_le_mul hn_le
    rcases Nat.lt_or_ge n.sqrt (2 ^ 32) with hr_lt | hr_ge
    · omega
    · have hsq1 : 2 ^ 32 * 2 ^ 32 ≤ n.sqrt * n.sqrt := Nat.mul_le_mul hr_ge hr_ge
      have hsq2 : n.sqrt * n.sqrt ≤ n := Nat.sqrt_le n
      have hpow : 2 ^ 32 * 2 ^ 32 = 2 ^ 64 := by decide
      omega

private theorem newtonRun_aux (n x y : Nat) (hn : 1 ≤ n)
    (hx : n.sqrt ≤ x) (hy : n.sqrt ≤ y)
    (hstep : x ≤ y → y = newtonStep n x ∨ x = n ∧ y = (n + 1) / 2) :
    newtonRun n x y = n.sqrt := by
  have hypos : 1 ≤ y := Nat.le_trans (sqrt_pos_of_pos hn) hy
  unfold newtonRun
  split
  · next hlt =>
    exact newtonRun_aux n y (newtonStep n y) hn hy (newtonStep_ge_sqrt n y hypos)
      (fun _ => Or.inl rfl)
  · next hge =>
    have hxy : x ≤ y := by omega
    rcases hstep hxy with rfl | ⟨rfl, rfl⟩
    · have hx1 : 1 ≤ x := Nat.le_trans (sqrt_pos_of_pos hn) hx
      have hx_le_div : x ≤ n / x := by
        unfold newtonStep at hxy
        omega
      have hmul : x * x ≤ x * (n / x) := Nat.mul_le_mul_left x hx_le_div
      have hle_n : x * x ≤ n := Nat.le_trans hmul (Nat.mul_div_le n x)
      have hle_sqrt : x ≤ n.sqrt := le_sqrt_of_sq_le hle_n
      omega
    · have hx1 : x ≤ 1 := by omega
      have hxeq : x = 1 := by omega
      rw [hxeq]
      rfl
termination_by x

theorem newtonRun_eq_sqrt (n : Nat) :
    newtonRun n n ((n + 1) / 2) = n.sqrt := by
  by_cases hn0 : n = 0
  · subst hn0
    unfold newtonRun
    simp
    rfl
  · exact newtonRun_aux n n ((n + 1) / 2) (by omega) (sqrt_le_self n)
      (sqrt_le_succ_div_two n) (fun _ => Or.inr ⟨rfl, rfl⟩)

private theorem avg_sub_sqrt (y r : Nat) (hy : r ≤ y) :
    (y + r) / 2 - r = (y - r) / 2 := by
  have : y + r = 2 * r + (y - r) := by omega
  rw [this]
  omega

private theorem newtonCount_le_aux (n : Nat) (hn : 1 ≤ n) : ∀ k x y,
    n.sqrt ≤ x → n.sqrt ≤ y →
    x - n.sqrt < 2 ^ k →
    (y < x → y - n.sqrt ≤ (x - n.sqrt) / 2) →
    newtonCount n x y ≤ k
  | 0, x, y, hx, hy, hdiff, _ => by
    have hxy : x = n.sqrt := by omega
    unfold newtonCount
    split
    · next hlt => omega
    · exact Nat.zero_le _
  | k + 1, x, y, hx, hy, hdiff, hhalf => by
    unfold newtonCount
    split
    · next hlt =>
      have hypos : 1 ≤ y := Nat.le_trans (sqrt_pos_of_pos hn) hy
      have hhalf' := hhalf hlt
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      have hdiff' : y - n.sqrt < 2 ^ k := by omega
      have hrec := newtonCount_le_aux n hn k y (newtonStep n y) hy
        (newtonStep_ge_sqrt n y hypos) hdiff'
        (fun hlt' => by
          have hy_gt : n.sqrt < y := by
            rcases Nat.lt_or_ge n.sqrt y with h | h
            · exact h
            · have heq : y = n.sqrt := by omega
              have hge := newtonStep_ge_sqrt n y hypos
              omega
          have havg := newtonStep_le_avg_sqrt n y hy_gt
          have hsub := avg_sub_sqrt y n.sqrt hy
          exact Nat.le_trans (Nat.sub_le_sub_right havg n.sqrt) (Nat.le_of_eq hsub))
      omega
    · exact Nat.zero_le _

theorem newtonCount_le (n : Nat) (hn : n < 2 ^ 64 - 1) :
    newtonCount n n ((n + 1) / 2) ≤ 64 := by
  by_cases hn0 : n = 0
  · subst hn0
    unfold newtonCount
    simp
  · have hn1 : 1 ≤ n := by omega
    unfold newtonCount
    split
    · next hlt =>
      have hy1 : 1 ≤ (n + 1) / 2 := by omega
      have hx1 : (n + 1) / 2 ≤ 2 ^ 63 - 1 := by omega
      have hdiff : (n + 1) / 2 - n.sqrt < 2 ^ 63 := by
        have hpow : 2 ^ 63 - 1 < 2 ^ 63 := by decide
        omega
      have hrec := newtonCount_le_aux n hn1 63 ((n + 1) / 2) (newtonStep n ((n + 1) / 2))
        (sqrt_le_succ_div_two n) (newtonStep_ge_sqrt n ((n + 1) / 2) hy1) hdiff
        (fun hlt' => by
          have hy_gt : n.sqrt < (n + 1) / 2 := by
            rcases Nat.lt_or_ge n.sqrt ((n + 1) / 2) with h | h
            · exact h
            · have hge := newtonStep_ge_sqrt n ((n + 1) / 2) hy1
              omega
          have havg := newtonStep_le_avg_sqrt n ((n + 1) / 2) hy_gt
          have hsub := avg_sub_sqrt ((n + 1) / 2) n.sqrt (sqrt_le_succ_div_two n)
          exact Nat.le_trans (Nat.sub_le_sub_right havg n.sqrt) (Nat.le_of_eq hsub))
      omega
    · exact Nat.zero_le _

end Lantern.Reference.IntegerSquareroot
