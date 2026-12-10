import EthLib.Consensus.Time
import EthLib.Consensus.Preset
import LanternReference.Common

/-!
EthLib-backed reference and ISA-independent `Lantern.Contract.Spec` for
`lantern_compute_activation_exit_epoch` (`docs/reference/helpers.md`, `Role: L1`,
`ARCHITECTURE.md` sections 3, 6, 8).

Computes `epoch + 1 + MAX_SEED_LOOKAHEAD` using
`EthLib.Consensus.computeActivationExitEpoch`, returning `Status.OK` (`0`) and
writing the result to `out` when `epoch + 5 < 2^64`, or returning
`Status.INVALID_OVERFLOW` (`4`) without writing `out` when `epoch + 5 >= 2^64`.
-/
namespace Lantern.Reference.ComputeActivationExitEpoch

open Lantern.Reference
open Lantern.Contract
open Lantern.Models

/-- ABI and preset arguments for `lantern_compute_activation_exit_epoch(epoch, out)`. -/
structure Args where
  preset : Preset
  epoch : Nat
  out : Nat
  deriving DecidableEq, Repr

/-- Map `Lantern.Models.Preset` to `EthLib.Consensus.Preset`. -/
def toEthLibPreset : Preset → EthLib.Consensus.Preset
  | .mainnet => EthLib.Consensus.Preset.mainnet
  | .minimal => EthLib.Consensus.Preset.minimal

/-- `MAX_SEED_LOOKAHEAD` for each build preset (`include/{mainnet,minimal}/preset.inc`). -/
def maxSeedLookahead (p : Preset) : Nat :=
  (toEthLibPreset p).MAX_SEED_LOOKAHEAD.toNat

theorem maxSeedLookahead_eq (p : Preset) : maxSeedLookahead p = 4 := by
  cases p <;> rfl

/-- ABI pointer arguments in signature order. -/
def argsList (a : Args) : List Nat := [a.epoch, a.out]

theorem readLE_lt (m : Memory) (a : Nat) : ∀ w, readLE m a w < 256 ^ w
  | 0 => by simp [readLE]
  | w + 1 => by
    have h1 := readLE_lt m (a + 1) w
    have h2 : (byteAt m a).toNat < 256 := (byteAt m a).toBitVec.isLt
    simp only [readLE, Nat.pow_succ]
    omega

theorem u64At_lt (m : Memory) (a : Nat) : u64At m a < 2 ^ 64 := by
  have h := readLE_lt m a 8
  have e : (256 : Nat) ^ 8 = 2 ^ 64 := by decide
  rwa [e] at h

/-- EthLib reference result for `lantern_compute_activation_exit_epoch`. -/
def ref (p : Preset) (epochVal : Nat) : Except EthLib.Base.ArithError Nat :=
  (EthLib.Consensus.computeActivationExitEpoch (toEthLibPreset p) (UInt64.ofNat epochVal)).map
    UInt64.toNat

theorem ref_eq_ok (p : Preset) (epochVal : Nat) (hlt : epochVal + 5 < 2 ^ 64) :
    ref p epochVal = .ok (epochVal + 5) := by
  have hep : epochVal < 2 ^ 64 := by omega
  have hmax : (toEthLibPreset p).MAX_SEED_LOOKAHEAD = 4 := by cases p <;> rfl
  have hep1 : epochVal + 1 < 2 ^ 64 := by omega
  have h1nat : (UInt64.ofNat epochVal).toNat = epochVal := UInt64.toNat_ofNat_of_lt' hep
  have h1add : (UInt64.ofNat epochVal + 1).toNat = epochVal + 1 := by
    rw [UInt64.toNat_add, h1nat, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt hep1]
  unfold ref EthLib.Consensus.computeActivationExitEpoch EthLib.Base.Uint64.addChecked
  rw [hmax]
  simp only [h1nat, show (1 : UInt64).toNat = 1 from rfl, hep1, ↓reduceIte]
  change Except.map UInt64.toNat
    (if (UInt64.ofNat epochVal + 1).toNat + (4 : UInt64).toNat < 2 ^ 64 then
      .ok ((UInt64.ofNat epochVal + 1) + 4)
     else Except.error EthLib.Base.ArithError.overflow) = .ok (epochVal + 5)
  simp only [h1add, show (4 : UInt64).toNat = 4 from rfl, hlt, ↓reduceIte, Except.map]
  congr 1
  rw [UInt64.toNat_add, h1add, show (4 : UInt64).toNat = 4 from rfl, Nat.mod_eq_of_lt hlt]

theorem ref_eq_overflow (p : Preset) (epochVal : Nat) (hlt : epochVal < 2 ^ 64)
    (hge : 2 ^ 64 ≤ epochVal + 5) :
    ref p epochVal = .error .overflow := by
  have hmax : (toEthLibPreset p).MAX_SEED_LOOKAHEAD = 4 := by cases p <;> rfl
  have h1nat : (UInt64.ofNat epochVal).toNat = epochVal := UInt64.toNat_ofNat_of_lt' hlt
  unfold ref EthLib.Consensus.computeActivationExitEpoch EthLib.Base.Uint64.addChecked
  rw [hmax]
  by_cases hep1 : epochVal + 1 < 2 ^ 64
  · have h1add : (UInt64.ofNat epochVal + 1).toNat = epochVal + 1 := by
      rw [UInt64.toNat_add, h1nat, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt hep1]
    simp only [h1nat, show (1 : UInt64).toNat = 1 from rfl, hep1, ↓reduceIte]
    change Except.map UInt64.toNat
      (if (UInt64.ofNat epochVal + 1).toNat + (4 : UInt64).toNat < 2 ^ 64 then
        .ok ((UInt64.ofNat epochVal + 1) + 4)
       else Except.error EthLib.Base.ArithError.overflow) =
      Except.error EthLib.Base.ArithError.overflow
    simp only [h1add, show (4 : UInt64).toNat = 4 from rfl,
      show ¬(epochVal + 1 + 4 < 2 ^ 64) by omega, ↓reduceIte, Except.map]
  · simp only [h1nat, show (1 : UInt64).toNat = 1 from rfl, hep1, ↓reduceIte]
    rfl

def entry (_ : Memory) (a : Args) : Prop :=
  a.epoch % 8 = 0 ∧ a.out % 8 = 0 ∧
  Fits a.epoch 8 ∧ Fits a.out 8 ∧
  Apart a.epoch 8 a.out 8

def readable (_ : Memory) (a : Args) (p : Address) : Prop :=
  Within a.epoch 8 p

def writable (_ : Memory) (a : Args) (p : Address) : Prop :=
  Within a.out 8 p

def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  match ref a.preset (u64At m a.epoch) with
  | .ok outVal => status = Status.OK ∧ HoldsU64 m' a.out outVal
  | .error .overflow => status = Status.INVALID_OVERFLOW
  | .error _ => False

theorem result_no_overflow {m : Memory} {a : Args} {status : Nat} {m' : Memory}
    (hlt : u64At m a.epoch + 5 < 2 ^ 64) :
    result m a status m' ↔ status = Status.OK ∧ HoldsU64 m' a.out (u64At m a.epoch + 5) := by
  unfold result
  rw [ref_eq_ok a.preset (u64At m a.epoch) hlt]

theorem result_overflow {m : Memory} {a : Args} {status : Nat} {m' : Memory}
    (hge : 2 ^ 64 ≤ u64At m a.epoch + 5) :
    result m a status m' ↔ status = Status.INVALID_OVERFLOW := by
  unfold result
  rw [ref_eq_overflow a.preset (u64At m a.epoch) (u64At_lt m a.epoch) hge]

/-- Documented stack bound per ISA (`docs/reference/helpers.md`). -/
def stackBytes : Isa → Nat
  | .x86_64 => 8
  | .arm64 => 0
  | .riscv64 => 0

/-- ISA-independent contract for `lantern_compute_activation_exit_epoch`. -/
def spec : Spec Args where
  name := "lantern_compute_activation_exit_epoch"
  entry := entry
  readable := readable
  writable := writable
  state _ _ _ := False
  resourceFootprint _ _ _ := False
  result := result
  sufficient _ _ := True
  secret _ _ _ := False
  callees := []
  effects _ _ _ effs := effs = []
  stackBound isa _ _ := stackBytes isa

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a s m' _ _ hres
  dsimp only [spec] at hres
  by_cases hlt : u64At m a.epoch + 5 < 2 ^ 64
  · rw [result_no_overflow hlt] at hres
    rw [hres.1]; decide
  · rw [result_overflow (by omega)] at hres
    rw [hres]; decide

end Lantern.Reference.ComputeActivationExitEpoch
