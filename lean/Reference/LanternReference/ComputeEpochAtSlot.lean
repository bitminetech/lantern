import EthLib.Consensus.Time
import EthLib.Consensus.Preset
import LanternReference.Common

/-!
EthLib-backed reference and ISA-independent `Lantern.Contract.Spec` for
`lantern_compute_epoch_at_slot` (`docs/reference/helpers.md`, `Role: L1`).

Computes `slot // SLOTS_PER_EPOCH` using `EthLib.Consensus.computeEpochAtSlot`,
parameterized over `mainnet` (`SLOTS_PER_EPOCH = 32`, `LOG2_SLOTS_PER_EPOCH = 5`)
and `minimal` (`SLOTS_PER_EPOCH = 8`, `LOG2_SLOTS_PER_EPOCH = 3`).
-/
namespace Lantern.Reference.ComputeEpochAtSlot

open Lantern.Reference
open Lantern.Contract
open Lantern.Models

/-- ABI and preset arguments for `lantern_compute_epoch_at_slot(slot, out)`. -/
structure Args where
  preset : Preset
  slot : Nat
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

def slotsPerEpoch (p : Preset) : Nat :=
  (toEthLibPreset p).SLOTS_PER_EPOCH.toNat

theorem slotsPerEpoch_eq_pow (p : Preset) :
    slotsPerEpoch p = 2 ^ log2SlotsPerEpoch p := by
  cases p <;> rfl

/-- EthLib reference value for `lantern_compute_epoch_at_slot`. -/
def ref (p : Preset) (slotVal : Nat) : Nat :=
  (EthLib.Consensus.computeEpochAtSlot (toEthLibPreset p) (UInt64.ofNat slotVal)).toNat

theorem ref_eq_div (p : Preset) (slotVal : Nat) (h : slotVal < 2 ^ 64) :
    ref p slotVal = slotVal / slotsPerEpoch p := by
  unfold ref EthLib.Consensus.computeEpochAtSlot slotsPerEpoch
  rw [UInt64.toNat_div, UInt64.toNat_ofNat_of_lt' h]

theorem ref_eq_shift (p : Preset) (slotVal : Nat) (h : slotVal < 2 ^ 64) :
    ref p slotVal = slotVal >>> log2SlotsPerEpoch p := by
  rw [ref_eq_div p slotVal h, slotsPerEpoch_eq_pow, Nat.shiftRight_eq_div_pow]

theorem ref_lt (p : Preset) (slotVal : Nat) (h : slotVal < 2 ^ 64) :
    ref p slotVal < 2 ^ 64 := by
  rw [ref_eq_div p slotVal h]
  have pos : 0 < slotsPerEpoch p := by cases p <;> decide
  exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) h

/-- ABI pointer arguments in signature order. -/
def argList (a : Args) : List Nat := [a.slot, a.out]

/-- Documented stack bound per ISA (`docs/reference/helpers.md`). -/
def stackBytes : Isa → Nat
  | .x86_64 => 8
  | .arm64 => 0
  | .riscv64 => 0

/-- ISA-independent contract for `lantern_compute_epoch_at_slot`. -/
def spec : Spec Args where
  name := "lantern_compute_epoch_at_slot"
  entry _ a :=
    a.slot % 8 = 0 ∧ a.out % 8 = 0 ∧
    Fits a.slot 8 ∧ Fits a.out 8 ∧ Apart a.slot 8 a.out 8
  readable _ a p := bytes a.slot 8 p
  writable _ a p := bytes a.out 8 p
  state _ _ _ := False
  resourceFootprint _ _ _ := False
  result m a status m' :=
    status = Status.OK ∧ HoldsU64 m' a.out (ref a.preset (u64At m a.slot))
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

end Lantern.Reference.ComputeEpochAtSlot
