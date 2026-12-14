import EthLib.Base.Uint64
import EthLib.Base.Proofs.Uint64
import LanternReference.Common

/-!
EthLib-backed specification and `Lantern.Contract.Spec` for `lantern_saturating_sub`
(`docs/reference/helpers.md`, `ARCHITECTURE.md` sections 3, 6, 8).
-/
namespace Lantern.Reference.SaturatingSub

open Lantern.Reference Lantern.Contract Lantern.Models

structure Args where
  a : Nat
  b : Nat
  out : Nat
  deriving DecidableEq

def argsList (x : Args) : List Nat := [x.a, x.b, x.out]

/-- EthLib reference definition for `lantern_saturating_sub`: `a - b` when `a > b`, else `0`. -/
def saturatingSub (a b : UInt64) : UInt64 :=
  EthLib.Base.Uint64.saturatingSub a b

theorem saturatingSub_toNat (a b : UInt64) :
    (saturatingSub a b).toNat = a.toNat - b.toNat :=
  EthLib.Base.Uint64.toNat_saturatingSub a b

theorem readLE_lt (m : Memory) (a w : Nat) : readLE m a w < 256 ^ w := by
  induction w generalizing a with
  | zero => simp [readLE]
  | succ w ih =>
    unfold readLE
    have hb : (byteAt m a).toNat < 256 := (byteAt m a).toBitVec.isLt
    have hr := ih (a + 1)
    rw [Nat.pow_succ']
    omega

theorem u64At_lt (m : Memory) (a : Nat) : u64At m a < 2 ^ 64 := by
  simpa [u64At] using readLE_lt m a 8

theorem saturatingSub_u64At (m : Memory) (a b : Nat) :
    (saturatingSub (UInt64.ofNat (u64At m a)) (UInt64.ofNat (u64At m b))).toNat =
      u64At m a - u64At m b := by
  rw [saturatingSub_toNat, UInt64.toNat_ofNat', UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt (u64At_lt m a), Nat.mod_eq_of_lt (u64At_lt m b)]

theorem u64At_of_sameBytes {m m' : Memory} {a : Nat} (h : SameBytes m m' a 8) :
    u64At m' a = u64At m a := by
  have step : ∀ w k, k + w ≤ 8 → readLE m' (a + k) w = readLE m (a + k) w := by
    intro w
    induction w with
    | zero => intro k _; rfl
    | succ w ih =>
      intro k hk
      unfold readLE byteAt
      have hbyte := h k (by omega)
      have htail := ih (k + 1) (by omega)
      rw [← Nat.add_assoc] at htail
      rw [hbyte, htail]
  exact step 8 0 (by omega)

def entry (_ : Memory) (x : Args) : Prop :=
  x.a % 8 = 0 ∧ x.b % 8 = 0 ∧ x.out % 8 = 0 ∧ Fits x.a 8 ∧ Fits x.b 8 ∧ Fits x.out 8

def readable (_ : Memory) (x : Args) (p : Address) : Prop :=
  Within x.a 8 p ∨ Within x.b 8 p

def writable (_ : Memory) (x : Args) (p : Address) : Prop :=
  Within x.out 8 p

def result (m : Memory) (x : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧
  u64At m' x.out = (saturatingSub (UInt64.ofNat (u64At m x.a)) (UInt64.ofNat (u64At m x.b))).toNat

def stackBound (isa : Isa) (_ : Memory) (_ : Args) : Nat :=
  match isa with
  | .x86_64 => 8
  | .arm64 => 0
  | .riscv64 => 0

def spec : Spec Args where
  name := "lantern_saturating_sub"
  entry := entry
  readable := readable
  writable := writable
  state := fun _ _ _ => False
  resourceFootprint := fun _ _ _ => False
  result := result
  sufficient := fun _ _ => True
  secret := fun _ _ _ => False
  callees := []
  effects := fun _ _ _ effs => effs = []
  stackBound := stackBound

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m x s m' _ _ hres
  rcases hres with ⟨rfl, _⟩
  decide

end Lantern.Reference.SaturatingSub
