import EthLib.Networking.ReqResp.Encoding
import LanternReference.Common

/-!
EthLib-backed Lean reference and ISA-independent contract for `lantern_compressed_len`
(`docs/reference/networking.md`, `EthLib.Networking.ReqResp.Encoding.maxCompressedLen`).
-/
namespace Lantern.Reference.CompressedLen

open Lantern.Reference Lantern.Contract
open EthLib.Base (ArithError)
open EthLib.Base.Uint64 (addChecked divChecked)
open EthLib.Networking.ReqResp

abbrev Args := UInt64

/-- Upper bound on the byte length of Snappy frames for a payload of `n` bytes:
`32 + n + n / 6` (matching `EthLib.Networking.ReqResp.maxCompressedLen`). -/
def boundNat (n : Nat) : Nat :=
  32 + n + n / 6

/-- Whether `boundNat n.toNat` overflows an unsigned 64-bit integer. -/
def overflow (n : UInt64) : Bool :=
  decide (2 ^ 64 ≤ boundNat n.toNat)

/-- Functional reference for `lantern_compressed_len(n) -> (bytes, overflow)`:
returns `none` on 64-bit overflow and `some bytes` otherwise. -/
def reference (n : UInt64) : Option UInt64 :=
  if overflow n then none else some (UInt64.ofNat (boundNat n.toNat))

theorem maxCompressedLen_eq_reference (n : UInt64) :
    maxCompressedLen n =
      match reference n with
      | some v => .ok v
      | none => .error .overflow := by
  unfold maxCompressedLen addChecked divChecked reference overflow boundNat
  have hdiv : (6 : UInt64) ≠ 0 := by decide
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have h6 : (6 : UInt64).toNat = 6 := rfl
  have hdiv_toNat : (n / 6).toNat = n.toNat / 6 := by
    rw [UInt64.toNat_div, h6]
  simp only [hdiv, ↓reduceIte, bind, Except.bind]
  by_cases h1 : (32 : UInt64).toNat + n.toNat < 2 ^ 64
  · have hadd1 : ((32 : UInt64) + n).toNat = 32 + n.toNat := by
      rw [UInt64.toNat_add, h32, Nat.mod_eq_of_lt (by rw [h32] at h1; exact h1)]
    simp only [h1, ↓reduceIte]
    by_cases h2 : (32 + n).toNat + (n / 6).toNat < 2 ^ 64
    · have hlt : 32 + n.toNat + n.toNat / 6 < 2 ^ 64 := by
        rw [hadd1, hdiv_toNat] at h2; exact h2
      have hnot : ¬ (2 ^ 64 ≤ 32 + n.toNat + n.toNat / 6) := by omega
      simp only [h2, ↓reduceIte, hnot, decide_false, Bool.false_eq_true]
      congr 1
      apply UInt64.eq_of_toBitVec_eq
      apply BitVec.eq_of_toNat_eq
      change ((32 + n) + n / 6).toNat = (UInt64.ofNat (32 + n.toNat + n.toNat / 6)).toNat
      rw [UInt64.toNat_add, hadd1, hdiv_toNat]
      simp [Nat.mod_eq_of_lt hlt]
    · have hge : 2 ^ 64 ≤ 32 + n.toNat + n.toNat / 6 := by
        rw [hadd1, hdiv_toNat] at h2; omega
      simp only [h2, ↓reduceIte, hge, decide_true]
  · have hge : 2 ^ 64 ≤ 32 + n.toNat + n.toNat / 6 := by
      rw [h32] at h1; omega
    simp only [h1, ↓reduceIte, hge, decide_true]

theorem boundNat_ge_32 (n : Nat) : 32 ≤ boundNat n := by
  unfold boundNat; omega

theorem boundNat_lt_2_pow_64_iff (n : Nat) :
    boundNat n < 2 ^ 64 ↔ n + 32 < 2 ^ 64 ∧ (n + 32) + n / 6 < 2 ^ 64 := by
  unfold boundNat; omega

/-- ISA-independent contract for `lantern_compressed_len` (`ARCHITECTURE.md` section 8). -/
def spec : Lantern.Contract.Spec Args where
  name := "lantern_compressed_len"
  entry := fun _ _ => True
  readable := fun _ _ _ => False
  writable := fun _ _ _ => False
  state := fun _ _ _ => False
  resourceFootprint := fun _ _ _ => False
  result := fun m n status m' =>
    (∀ p, m' p = m p) ∧
    (boundNat n.toNat < 2 ^ 64 → status = boundNat n.toNat) ∧
    (2 ^ 64 ≤ boundNat n.toNat → status < 2 ^ 64)
  sufficient := fun _ n => boundNat n.toNat < 2 ^ 64
  secret := fun _ _ _ => False
  callees := []
  effects := fun _ _ _ effs => effs = []
  stackBound := fun isa _ _ =>
    match isa with
    | .x86_64 => 8
    | .arm64 => 0
    | .riscv64 => 0

/-- Providing non-overflowing input `n` guarantees `boundNat n.toNat ≥ 32`, ruling out
`Status.BUFFER_TOO_SMALL = 1`. -/
theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m n s m' _ hs hres
  have hge := boundNat_ge_32 n.toNat
  have hst := hres.2.1 hs
  rw [hst]
  change boundNat n.toNat ≠ 1
  omega

end Lantern.Reference.CompressedLen
