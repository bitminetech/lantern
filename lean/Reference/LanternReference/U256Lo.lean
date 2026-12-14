import EthLib.Base.U256
import EthLib.Base.Proofs.U256
import LanternReference.Common

/-!
EthLib-backed Lean reference and ISA-independent contract for `lantern_u256_lo`
(`docs/reference/fork-choice.md`, `EthLib.Base.U256`).

Role: L0. Leaf function (`bellatrix.o`, `mainnet` and `minimal`).
Returns `1` in the integer return register (`rax`/`x0`/`a0`) when the 32-byte little-endian
`Uint256` at `a` is strictly below the one at `b`, else `0`.
-/
namespace Lantern.Reference.U256Lo

open Lantern.Reference
open Lantern.Contract
open Lantern.Models

/-- ABI arguments of `lantern_u256_lo(a, b) -> flag`. -/
structure Args where
  a : Nat
  b : Nat
  deriving DecidableEq, Repr

/-- Register-order argument list for `Lantern.Proofs.<ISA>.Contract`. -/
def argsList (x : Args) : List Nat := [x.a, x.b]

/-- Read a 32-byte little-endian `Uint256` at `p` into `EthLib.Base.U256`. -/
def u256At (m : Memory) (p : Nat) : EthLib.Base.U256 :=
  BitVec.ofNat 256 (EthLib.Base.ByteOrder.ofLE (Vector.ofFn fun i : Fin 32 => byteAt m (p + i.val)))

/-- EthLib reference predicate: `a < b` as 256-bit unsigned integers (`EthLib.Base.U256`). -/
def u256Lo (m : Memory) (x : Args) : Bool :=
  decide (u256At m x.a < u256At m x.b)

/-- Limb-wise comparison from most significant 64-bit limb (`+24`) down to least significant (`+0`). -/
def limbsLo (a3 a2 a1 a0 b3 b2 b1 b0 : Nat) : Bool :=
  if a3 < b3 then true
  else if b3 < a3 then false
  else if a2 < b2 then true
  else if b2 < a2 then false
  else if a1 < b1 then true
  else if b1 < a1 then false
  else decide (a0 < b0)

theorem readLE_lt (m : Memory) (p : Nat) : ∀ w, readLE m p w < 256 ^ w
  | 0 => by simp [readLE]
  | w + 1 => by
    have ih := readLE_lt m (p + 1) w
    have hb : (byteAt m p).toNat < 256 := (byteAt m p).toBitVec.isLt
    simp only [readLE, Nat.pow_succ]
    omega

theorem u64At_lt (m : Memory) (p : Nat) : u64At m p < 2 ^ 64 := by
  have h := readLE_lt m p 8
  have e : (256 : Nat) ^ 8 = 2 ^ 64 := by decide
  rwa [e] at h

private theorem ofLE_ofFn_eq_readLE (m : Memory) :
    ∀ (n p : Nat),
      EthLib.Base.ByteOrder.ofLE (Vector.ofFn fun i : Fin n => byteAt m (p + i.val)) = readLE m p n
  | 0, p => by
    simp [EthLib.Base.ByteOrder.ofLE_eq_foldr, Vector.toList_ofFn, readLE]
  | n + 1, p => by
    rw [EthLib.Base.ByteOrder.ofLE_ofFn_succ]
    simp only [Fin.val_zero, Nat.add_zero, Fin.val_succ, readLE]
    have hfun : (fun i : Fin n => byteAt m (p + (i.val + 1))) =
        (fun i : Fin n => byteAt m (p + 1 + i.val)) := by
      funext i; congr 1; omega
    rw [hfun, ofLE_ofFn_eq_readLE m n (p + 1)]

private theorem readLE_add (m : Memory) :
    ∀ (k n p : Nat), readLE m p (k + n) = readLE m p k + 256 ^ k * readLE m (p + k) n
  | 0, n, p => by simp [readLE]
  | k + 1, n, p => by
    rw [Nat.add_right_comm, readLE, readLE, readLE_add m k n (p + 1)]
    have hp : p + 1 + k = p + (k + 1) := by omega
    rw [hp, Nat.pow_succ', Nat.mul_add, ← Nat.mul_assoc]
    omega

theorem u256At_toNat_eq_limbs (m : Memory) (p : Nat) :
    (u256At m p).toNat =
      u64At m p + 2 ^ 64 * (u64At m (p + 8) + 2 ^ 64 * (u64At m (p + 16) + 2 ^ 64 * u64At m (p + 24))) := by
  unfold u256At
  rw [ofLE_ofFn_eq_readLE m 32 p]
  have hlt : readLE m p 32 < 2 ^ 256 := by
    have h := readLE_lt m p 32
    rwa [show (256 : Nat) ^ 32 = 2 ^ 256 by decide] at h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have h1 := readLE_add m 8 24 p
  have h2 := readLE_add m 8 16 (p + 8)
  have h3 := readLE_add m 8 8 (p + 16)
  have e8 : (256 : Nat) ^ 8 = 2 ^ 64 := by decide
  rw [e8] at h1 h2 h3
  have ha1 : p + 8 + 8 = p + 16 := by omega
  have ha2 : p + 16 + 8 = p + 24 := by omega
  rw [ha1] at h2; rw [ha2] at h3
  change readLE m p (8 + 24) = _ at h1
  change readLE m (p + 8) (8 + 16) = _ at h2
  change readLE m (p + 16) (8 + 8) = _ at h3
  unfold u64At
  rw [h1, h2, h3]

private theorem lex_lt_iff (B a1 a0 b1 b0 : Nat) (ha0 : a0 < B) (hb0 : b0 < B) :
    a0 + B * a1 < b0 + B * b1 ↔ (a1 < b1 ∨ (a1 = b1 ∧ a0 < b0)) := by
  constructor
  · intro h
    by_cases hlt : a1 < b1
    · exact Or.inl hlt
    · by_cases hgt : b1 < a1
      · exfalso
        have hle : B * (b1 + 1) ≤ B * a1 := Nat.mul_le_mul_left B hgt
        rw [Nat.mul_succ] at hle
        omega
      · have heq : a1 = b1 := by omega
        subst heq
        exact Or.inr ⟨rfl, Nat.lt_of_add_lt_add_right h⟩
  · rintro (hlt | ⟨rfl, hlt⟩)
    · have hle : B * (a1 + 1) ≤ B * b1 := Nat.mul_le_mul_left B hlt
      rw [Nat.mul_succ] at hle
      omega
    · omega

private theorem limbsLo_iff (a3 a2 a1 a0 b3 b2 b1 b0 : Nat) :
    limbsLo a3 a2 a1 a0 b3 b2 b1 b0 = true ↔
      (a3 < b3 ∨ (a3 = b3 ∧ (a2 < b2 ∨ (a2 = b2 ∧ (a1 < b1 ∨ (a1 = b1 ∧ a0 < b0)))))) := by
  unfold limbsLo
  by_cases h3l : a3 < b3
  · simp [h3l]
  · by_cases h3g : b3 < a3
    · simp only [h3l, h3g, ↓reduceIte, Bool.false_eq_true, false_iff]
      rintro (h | ⟨h, _⟩) <;> omega
    · have h3e : a3 = b3 := by omega
      subst h3e
      simp only [Nat.lt_irrefl, ↓reduceIte, true_and, false_or]
      by_cases h2l : a2 < b2
      · simp [h2l]
      · by_cases h2g : b2 < a2
        · simp only [h2l, h2g, ↓reduceIte, Bool.false_eq_true, false_iff]
          rintro (h | ⟨h, _⟩) <;> omega
        · have h2e : a2 = b2 := by omega
          subst h2e
          simp only [Nat.lt_irrefl, ↓reduceIte, true_and, false_or]
          by_cases h1l : a1 < b1
          · simp [h1l]
          · by_cases h1g : b1 < a1
            · simp only [h1l, h1g, ↓reduceIte, Bool.false_eq_true, false_iff]
              rintro (h | ⟨h, _⟩) <;> omega
            · have h1e : a1 = b1 := by omega
              subst h1e
              simp [Nat.lt_irrefl]

theorem u256Lo_eq_limbsLo (m : Memory) (x : Args) :
    u256Lo m x = limbsLo
      (u64At m (x.a + 24)) (u64At m (x.a + 16)) (u64At m (x.a + 8)) (u64At m x.a)
      (u64At m (x.b + 24)) (u64At m (x.b + 16)) (u64At m (x.b + 8)) (u64At m x.b) := by
  unfold u256Lo
  simp only [BitVec.lt_def, u256At_toNat_eq_limbs m x.a, u256At_toNat_eq_limbs m x.b]
  have ha0 := u64At_lt m x.a
  have ha1 := u64At_lt m (x.a + 8)
  have ha2 := u64At_lt m (x.a + 16)
  have ha3 := u64At_lt m (x.a + 24)
  have hb0 := u64At_lt m x.b
  have hb1 := u64At_lt m (x.b + 8)
  have hb2 := u64At_lt m (x.b + 16)
  have hb3 := u64At_lt m (x.b + 24)
  have h01 : u64At m x.a + 2 ^ 64 * u64At m (x.a + 8) < 2 ^ 64 * 2 ^ 64 := by
    have hle : 2 ^ 64 * (u64At m (x.a + 8) + 1) ≤ 2 ^ 64 * 2 ^ 64 := Nat.mul_le_mul_left _ ha1
    rw [Nat.mul_succ] at hle; omega
  have h02 : u64At m x.b + 2 ^ 64 * u64At m (x.b + 8) < 2 ^ 64 * 2 ^ 64 := by
    have hle : 2 ^ 64 * (u64At m (x.b + 8) + 1) ≤ 2 ^ 64 * 2 ^ 64 := Nat.mul_le_mul_left _ hb1
    rw [Nat.mul_succ] at hle; omega
  have h012_a : u64At m x.a + 2 ^ 64 * (u64At m (x.a + 8) + 2 ^ 64 * u64At m (x.a + 16)) <
      2 ^ 64 * (2 ^ 64 * 2 ^ 64) := by
    have : u64At m (x.a + 8) + 2 ^ 64 * u64At m (x.a + 16) < 2 ^ 64 * 2 ^ 64 := by
      have hle : 2 ^ 64 * (u64At m (x.a + 16) + 1) ≤ 2 ^ 64 * 2 ^ 64 := Nat.mul_le_mul_left _ ha2
      rw [Nat.mul_succ] at hle; omega
    have hle : 2 ^ 64 * (u64At m (x.a + 8) + 2 ^ 64 * u64At m (x.a + 16) + 1) ≤ 2 ^ 64 * (2 ^ 64 * 2 ^ 64) :=
      Nat.mul_le_mul_left _ this
    rw [Nat.mul_succ] at hle; omega
  have h012_b : u64At m x.b + 2 ^ 64 * (u64At m (x.b + 8) + 2 ^ 64 * u64At m (x.b + 16)) <
      2 ^ 64 * (2 ^ 64 * 2 ^ 64) := by
    have : u64At m (x.b + 8) + 2 ^ 64 * u64At m (x.b + 16) < 2 ^ 64 * 2 ^ 64 := by
      have hle : 2 ^ 64 * (u64At m (x.b + 16) + 1) ≤ 2 ^ 64 * 2 ^ 64 := Nat.mul_le_mul_left _ hb2
      rw [Nat.mul_succ] at hle; omega
    have hle : 2 ^ 64 * (u64At m (x.b + 8) + 2 ^ 64 * u64At m (x.b + 16) + 1) ≤ 2 ^ 64 * (2 ^ 64 * 2 ^ 64) :=
      Nat.mul_le_mul_left _ this
    rw [Nat.mul_succ] at hle; omega
  have hr3 : ∀ {p0 p1 p2 p3 : Nat},
      p0 + 2 ^ 64 * (p1 + 2 ^ 64 * (p2 + 2 ^ 64 * p3)) =
        (p0 + 2 ^ 64 * (p1 + 2 ^ 64 * p2)) + (2 ^ 64 * (2 ^ 64 * 2 ^ 64)) * p3 := by
    intro p0 p1 p2 p3
    simp only [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
  have hr2 : ∀ {p0 p1 p2 : Nat},
      p0 + 2 ^ 64 * (p1 + 2 ^ 64 * p2) = (p0 + 2 ^ 64 * p1) + (2 ^ 64 * 2 ^ 64) * p2 := by
    intro p0 p1 p2
    simp only [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
  rw [Bool.eq_iff_iff, decide_eq_true_eq, limbsLo_iff, hr3, hr3,
      lex_lt_iff _ _ _ _ _ h012_a h012_b, hr2, hr2,
      lex_lt_iff _ _ _ _ _ h01 h02, lex_lt_iff (2 ^ 64) _ _ _ _ ha0 hb0]

/-- Caller must:
- `a` and `b` are 8-byte aligned, non-wrapping 32-byte `Uint256` input buffers. -/
def entry (_ : Memory) (x : Args) : Prop :=
  x.a % 8 = 0 ∧ Fits x.a 32 ∧
  x.b % 8 = 0 ∧ Fits x.b 32

/-- Declared readable footprint: the two 32-byte input buffers `a` and `b`. -/
def readable (_ : Memory) (x : Args) (p : Address) : Prop :=
  Within x.a 32 p ∨ Within x.b 32 p

/-- Reference behaviour: leaves all memory unchanged and returns `1` when `a < b` (unsigned
256-bit comparison via `EthLib.Base.U256`), else `0`, in the ABI integer return register. -/
def result (m : Memory) (x : Args) (status : Nat) (m' : Memory) : Prop :=
  (∀ p, m' p = m p) ∧
  status = if u256Lo m x then 1 else 0

/-- Documented stack bound per ISA (`docs/reference/fork-choice.md`). -/
def stackBound (isa : Isa) (_ : Memory) (_ : Args) : Nat :=
  match isa with
  | .x86_64 => 8
  | .arm64 => 0
  | .riscv64 => 0

/-- ISA-independent contract for `lantern_u256_lo` (`docs/reference/fork-choice.md`, Role L0).
`lantern_u256_lo(a, b) -> flag` returns `0`/`1` in the integer return register rather than a
`LANTERN_OK`/`LANTERN_BUFFER_TOO_SMALL` status code; `sufficient := False` reflects that no
`BUFFER_TOO_SMALL` status contract applies (`ARCHITECTURE.md` section 8). -/
def spec : Spec Args where
  name := "lantern_u256_lo"
  entry := entry
  readable := readable
  writable := fun _ _ _ => False
  state := fun _ _ _ => False
  resourceFootprint := fun _ _ _ => False
  result := result
  sufficient := fun _ _ => False
  secret := fun _ _ _ => False
  callees := []
  effects := fun _ _ _ effs => effs = []
  stackBound := stackBound

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro _ _ _ _ _ hs _
  cases hs

end Lantern.Reference.U256Lo
