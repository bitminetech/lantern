import EthLib.Consensus.DataAvailability.Column
import EthLib.Consensus.Preset
import EthLib.Consensus.Config
import LanternReference.Common

/-!
EthLib-backed reference and ISA-independent `Lantern.Contract.Spec` for
`lantern_compute_max_request_data_column_sidecars` (`docs/reference/networking.md`,
`Role: L1`, `ARCHITECTURE.md` sections 3, 6, 8).

Computes `MAX_REQUEST_BLOCKS_DENEB * NUMBER_OF_COLUMNS` using
`EthLib.Consensus.computeMaxRequestDataColumnSidecars`, returning `Status.OK` (`0`)
and writing the `UInt64` product to `out` when the product fits in `UInt64`, or
returning `Status.INVALID_OVERFLOW` (`4`) and leaving memory unchanged otherwise.
-/
namespace Lantern.Reference.ComputeMaxRequestDataColumnSidecars

open Lantern.Reference
open Lantern.Contract
open Lantern.Models

/-- ABI and preset arguments for `lantern_compute_max_request_data_column_sidecars(config, out)`. -/
structure Args where
  preset : Preset
  config : Nat
  out : Nat
  deriving DecidableEq, Repr

/-- ABI pointer arguments in signature order. -/
def argsList (a : Args) : List Nat := [a.config, a.out]

/-- Total byte size of `Config` (`include/lantern.inc`, `CONFIG_SIZE`). -/
def configSize : Nat := 1928

/-- Byte offset of `CONFIG_MAX_REQUEST_BLOCKS_DENEB` inside `Config` (`include/lantern.inc`). -/
def maxRequestBlocksDenebOffset : Nat := 320

/-- Map `Lantern.Models.Preset` to `EthLib.Consensus.Preset`. -/
def toEthLibPreset : Preset → EthLib.Consensus.Preset
  | .mainnet => EthLib.Consensus.Preset.mainnet
  | .minimal => EthLib.Consensus.Preset.minimal

/-- `NUMBER_OF_COLUMNS` for each preset (`128` for both `mainnet` and `minimal`). -/
def numberOfColumns (p : Preset) : Nat :=
  (toEthLibPreset p).NUMBER_OF_COLUMNS.toNat

theorem numberOfColumns_eq (p : Preset) : numberOfColumns p = 128 := by
  cases p <;> decide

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

/-- Construct an `EthLib.Consensus.Config` reading `MAX_REQUEST_BLOCKS_DENEB` from memory. -/
def configAt (m : Memory) (configPtr : Nat) : EthLib.Consensus.Config :=
  { EthLib.Consensus.Config.mainnet with
    MAX_REQUEST_BLOCKS_DENEB := UInt64.ofNat (u64At m (configPtr + maxRequestBlocksDenebOffset)) }

/-- EthLib-backed reference for `lantern_compute_max_request_data_column_sidecars`:
`some prod` when `MAX_REQUEST_BLOCKS_DENEB * NUMBER_OF_COLUMNS < 2^64`, `none` on overflow. -/
def ref (p : Preset) (m : Memory) (configPtr : Nat) : Option Nat :=
  let ep := toEthLibPreset p
  let cfg := configAt m configPtr
  if cfg.MAX_REQUEST_BLOCKS_DENEB.toNat * ep.NUMBER_OF_COLUMNS.toNat < 2 ^ 64 then
    some (EthLib.Consensus.computeMaxRequestDataColumnSidecars ep cfg).toNat
  else
    none

theorem ref_eq_if (p : Preset) (m : Memory) (configPtr : Nat) :
    ref p m configPtr =
      if u64At m (configPtr + 320) * 128 < 2 ^ 64 then
        some (u64At m (configPtr + 320) * 128)
      else
        none := by
  unfold ref EthLib.Consensus.computeMaxRequestDataColumnSidecars configAt maxRequestBlocksDenebOffset
  have hMod : (UInt64.ofNat (u64At m (configPtr + 320))).toNat = u64At m (configPtr + 320) :=
    UInt64.toNat_ofNat_of_lt' (u64At_lt m (configPtr + 320))
  have hCols : (toEthLibPreset p).NUMBER_OF_COLUMNS.toNat = 128 := numberOfColumns_eq p
  dsimp only
  rw [hMod, hCols]
  by_cases hc : u64At m (configPtr + 320) * 128 < 2 ^ 64
  · simp only [hc, ↓reduceIte, UInt64.toNat_mul, hMod, hCols, Nat.mod_eq_of_lt hc]
  · simp only [hc, ↓reduceIte]

theorem ref_lt {p : Preset} {m : Memory} {configPtr v : Nat}
    (hv : ref p m configPtr = some v) : v < 2 ^ 64 := by
  rw [ref_eq_if] at hv
  split at hv
  · next hc => simp only [Option.some.injEq] at hv; subst hv; exact hc
  · cases hv

/-- Caller must:
- `config` is 8-byte aligned and non-wrapping over `CONFIG_SIZE` (`1928`) bytes.
- `out` is 8-byte aligned, non-wrapping over `8` bytes, and byte-disjoint from `config`. -/
def entry (_ : Memory) (a : Args) : Prop :=
  a.config % 8 = 0 ∧ a.out % 8 = 0 ∧
  Fits a.config configSize ∧ Fits a.out 8 ∧
  Apart a.config configSize a.out 8

def readable (_ : Memory) (a : Args) (p : Address) : Prop :=
  Within a.config configSize p

def writable (_ : Memory) (a : Args) (p : Address) : Prop :=
  Within a.out 8 p

def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  match ref a.preset m a.config with
  | some val => status = Status.OK ∧ HoldsU64 m' a.out val
  | none => status = Status.INVALID_OVERFLOW ∧ ∀ p, m' p = m p

theorem result_no_overflow {m : Memory} {a : Args} {status : Nat} {m' : Memory}
    (hlt : u64At m (a.config + 320) * 128 < 2 ^ 64) :
    result m a status m' ↔
      status = Status.OK ∧ HoldsU64 m' a.out (u64At m (a.config + 320) * 128) := by
  unfold result
  rw [ref_eq_if]; simp only [hlt, ↓reduceIte]

theorem result_overflow {m : Memory} {a : Args} {status : Nat} {m' : Memory}
    (hge : 2 ^ 64 ≤ u64At m (a.config + 320) * 128) :
    result m a status m' ↔
      status = Status.INVALID_OVERFLOW ∧ ∀ p, m' p = m p := by
  unfold result
  rw [ref_eq_if]; simp only [show ¬(u64At m (a.config + 320) * 128 < 2 ^ 64) by omega, ↓reduceIte]

/-- Documented stack bound per ISA (`docs/reference/networking.md`). -/
def stackBytes : Isa → Nat
  | .x86_64 => 8
  | .arm64 => 0
  | .riscv64 => 0

/-- ISA-independent contract for `lantern_compute_max_request_data_column_sidecars`. -/
def spec : Spec Args where
  name := "lantern_compute_max_request_data_column_sidecars"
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
  by_cases hlt : u64At m (a.config + 320) * 128 < 2 ^ 64
  · rw [result_no_overflow hlt] at hres
    rw [hres.1]; decide
  · rw [result_overflow (by omega)] at hres
    rw [hres.1]; decide

end Lantern.Reference.ComputeMaxRequestDataColumnSidecars
