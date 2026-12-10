import EthLib.Consensus.Time
import EthLib.Consensus.Preset
import LanternReference.Common

/-!
EthLib-backed reference and ISA-independent `Lantern.Contract.Spec` for
`lantern_compute_start_slot_at_epoch` (`docs/reference/helpers.md`, `Role: L1`).

Computes `epoch * SLOTS_PER_EPOCH` using `EthLib.Consensus.computeStartSlotAtEpoch`,
returning `LANTERN_INVALID_OVERFLOW` when the product leaves the `UInt64` range,
parameterized over `mainnet` (`SLOTS_PER_EPOCH = 32`, `LOG2_SLOTS_PER_EPOCH = 5`)
and `minimal` (`SLOTS_PER_EPOCH = 8`, `LOG2_SLOTS_PER_EPOCH = 3`).
-/
namespace Lantern.Reference.ComputeStartSlotAtEpoch

open Lantern.Reference
open Lantern.Contract
open Lantern.Models

/-- ABI and preset arguments for `lantern_compute_start_slot_at_epoch(epoch, out)`. -/
structure Args where
  preset : Preset
  epoch : Nat
  out : Nat
  deriving DecidableEq, Repr

/-- Map `Lantern.Models.Preset` to `EthLib.Consensus.Preset`. -/
def toEthLibPreset : Preset → EthLib.Consensus.Preset
  | .mainnet => EthLib.Consensus.Preset.mainnet
  | .minimal => EthLib.Consensus.Preset.minimal

/-- `LOG2_SLOTS_PER_EPOCH` for each build preset (`include/{mainnet,minimal}/preset.inc`). -/
def log2SlotsPerEpoch : Preset → Nat
  | .mainnet => 5
  | .minimal => 3

/-- Shift-right count `64 - LOG2_SLOTS_PER_EPOCH` used to detect `UInt64` overflow. -/
def shiftLimit (p : Preset) : Nat :=
  64 - log2SlotsPerEpoch p

def slotsPerEpoch (p : Preset) : Nat :=
  (toEthLibPreset p).SLOTS_PER_EPOCH.toNat

theorem slotsPerEpoch_eq_pow (p : Preset) :
    slotsPerEpoch p = 2 ^ log2SlotsPerEpoch p := by
  cases p <;> rfl

/-- EthLib reference value for `lantern_compute_start_slot_at_epoch`:
`some slot` on success, `none` on `UInt64` overflow (`LANTERN_INVALID_OVERFLOW`). -/
def ref (p : Preset) (epochVal : Nat) : Option Nat :=
  match EthLib.Consensus.computeStartSlotAtEpoch (toEthLibPreset p) (UInt64.ofNat epochVal) with
  | .ok v => some v.toNat
  | .error _ => none

theorem ref_eq_if (p : Preset) (epochVal : Nat) (h64 : epochVal < 2 ^ 64) :
    ref p epochVal =
      if epochVal >>> shiftLimit p = 0 then
        some (epochVal <<< log2SlotsPerEpoch p)
      else
        none := by
  unfold ref EthLib.Consensus.computeStartSlotAtEpoch EthLib.Base.Uint64.mulChecked
  have hMod : (UInt64.ofNat epochVal).toNat = epochVal := by
    rw [UInt64.toNat_ofNat_of_lt' h64]
  have hSpe : (toEthLibPreset p).SLOTS_PER_EPOCH.toNat = 2 ^ log2SlotsPerEpoch p := by
    cases p <;> rfl
  have hPowMul : 2 ^ shiftLimit p * 2 ^ log2SlotsPerEpoch p = 2 ^ 64 := by
    cases p <;> decide
  have hShr : epochVal >>> shiftLimit p = epochVal / 2 ^ shiftLimit p :=
    Nat.shiftRight_eq_div_pow _ _
  have hShl : epochVal <<< log2SlotsPerEpoch p = epochVal * 2 ^ log2SlotsPerEpoch p :=
    Nat.shiftLeft_eq _ _
  have hCond : epochVal * 2 ^ log2SlotsPerEpoch p < 2 ^ 64 ↔ epochVal >>> shiftLimit p = 0 := by
    rw [hShr, ← hPowMul]
    constructor
    · intro h
      exact Nat.div_eq_of_lt (Nat.lt_of_mul_lt_mul_right h)
    · intro h
      have hlt : epochVal < 2 ^ shiftLimit p := by
        by_cases hlt' : epochVal < 2 ^ shiftLimit p
        · exact hlt'
        · have hge : 2 ^ shiftLimit p ≤ epochVal := Nat.le_of_not_lt hlt'
          have hdiv : 1 ≤ epochVal / 2 ^ shiftLimit p :=
            Nat.div_pos hge (Nat.pow_pos (by decide))
          omega
      exact Nat.mul_lt_mul_of_pos_right hlt (Nat.pow_pos (by decide))
  rw [hMod, hSpe]
  by_cases hc : epochVal * 2 ^ log2SlotsPerEpoch p < 2 ^ 64
  · have hc' : epochVal >>> shiftLimit p = 0 := hCond.mp hc
    simp only [hc, ↓reduceIte, hc']
    congr 1
    rw [UInt64.toNat_mul, hMod, hSpe, Nat.mod_eq_of_lt hc, hShl]
  · have hc' : epochVal >>> shiftLimit p ≠ 0 := fun heq => hc (hCond.mpr heq)
    simp only [hc, ↓reduceIte, hc']

theorem ref_lt {p : Preset} {epochVal v : Nat} (h64 : epochVal < 2 ^ 64)
    (hv : ref p epochVal = some v) : v < 2 ^ 64 := by
  rw [ref_eq_if p epochVal h64] at hv
  split at hv
  · next hzero =>
    simp only [Option.some.injEq] at hv
    subst hv
    have hShr : epochVal / 2 ^ shiftLimit p = 0 := by
      rwa [← Nat.shiftRight_eq_div_pow]
    have hlt : epochVal < 2 ^ shiftLimit p := by
      by_cases hlt' : epochVal < 2 ^ shiftLimit p
      · exact hlt'
      · have hdiv : 1 ≤ epochVal / 2 ^ shiftLimit p :=
          Nat.div_pos (Nat.le_of_not_lt hlt') (Nat.pow_pos (by decide))
        omega
    have hPowMul : 2 ^ shiftLimit p * 2 ^ log2SlotsPerEpoch p = 2 ^ 64 := by
      cases p <;> decide
    rw [Nat.shiftLeft_eq, ← hPowMul]
    exact Nat.mul_lt_mul_of_pos_right hlt (Nat.pow_pos (by decide))
  · cases hv

/-- ABI pointer arguments in signature order. -/
def argList (a : Args) : List Nat := [a.epoch, a.out]

/-- Documented stack bound per ISA (`docs/reference/helpers.md`). -/
def stackBytes : Isa → Nat
  | .x86_64 => 8
  | .arm64 => 0
  | .riscv64 => 0

/-- ISA-independent contract for `lantern_compute_start_slot_at_epoch`. -/
def spec : Spec Args where
  name := "lantern_compute_start_slot_at_epoch"
  entry _ a :=
    a.epoch % 8 = 0 ∧ a.out % 8 = 0 ∧
    Fits a.epoch 8 ∧ Fits a.out 8 ∧ Apart a.epoch 8 a.out 8
  readable _ a p := bytes a.epoch 8 p
  writable _ a p := bytes a.out 8 p
  state _ _ _ := False
  resourceFootprint _ _ _ := False
  result m a status m' :=
    match ref a.preset (u64At m a.epoch) with
    | some slotVal => status = Status.OK ∧ HoldsU64 m' a.out slotVal
    | none => status = Status.INVALID_OVERFLOW
  sufficient _ _ := True
  secret _ _ _ := False
  callees := []
  effects _ _ _ effs := effs = []
  stackBound isa _ _ := stackBytes isa

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a s m' _ _ hres
  dsimp only [spec] at hres
  cases href : ref a.preset (u64At m a.epoch) with
  | some _ => rw [href] at hres; rw [hres.1]; decide
  | none => rw [href] at hres; rw [hres]; decide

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

end Lantern.Reference.ComputeStartSlotAtEpoch
