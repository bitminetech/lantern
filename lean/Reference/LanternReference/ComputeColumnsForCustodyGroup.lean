import EthLib.Consensus.DataAvailability.Custody
import LanternReference.Common

/-!
EthLib-backed reference and ISA-independent `Lantern.Contract.Spec` for
`lantern_compute_columns_for_custody_group` (`docs/reference/networking.md`, `Role: L1`,
`ARCHITECTURE.md` sections 3, 6, 8).

In Fulu and Gloas, computes the column indices `G * i + g` for `i < 128 / G` where
`G = config.NUMBER_OF_CUSTODY_GROUPS` (at byte offset `296` of `Config`) and `g = custody_group`,
using `EthLib.Consensus.DataAvailability.computeColumnsForCustodyGroup`.
- If `g ≥ G`, returns `Status.INVALID_CUSTODY_GROUP` (`42`).
- Otherwise, if `out.size < 24 + 8 * (128 / G)`, returns `Status.BUFFER_TOO_SMALL` (`1`).
- Otherwise, writes `out.offset := 24`, `out.count := 128 / G`, and each column index at
  `out + 24 + 8 * i`, and returns `Status.OK` (`0`).
-/
namespace Lantern.Reference.ComputeColumnsForCustodyGroup

open Lantern.Reference
open Lantern.Contract
open Lantern.Models

/-- Total byte size of `Config` (`CONFIG_SIZE` in `include/lantern.inc`). -/
def configSize : Nat := 1928

/-- Byte offset of `NUMBER_OF_CUSTODY_GROUPS` in `Config` (`CONFIG_NUMBER_OF_CUSTODY_GROUPS`). -/
def numberOfCustodyGroupsOffset : Nat := 296

/-- ABI, preset, and fork arguments for `lantern_compute_columns_for_custody_group(custody_group, config, out)`. -/
structure Args where
  preset : Preset
  fork : Fork
  custodyGroup : Nat
  config : Nat
  out : Nat
  deriving DecidableEq, Repr

/-- ABI pointer arguments in signature order. -/
def argsList (a : Args) : List Nat := [a.custodyGroup, a.config, a.out]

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

/-- Map `Lantern.Models.Preset` to `EthLib.Consensus.Preset`. -/
def toEthLibPreset : Preset → EthLib.Consensus.Preset
  | .mainnet => EthLib.Consensus.Preset.mainnet
  | .minimal => EthLib.Consensus.Preset.minimal

/-- `NUMBER_OF_COLUMNS` from `EthLib.Consensus.Preset` (128 for both `mainnet` and `minimal`). -/
def numberOfColumns (p : Preset) : Nat :=
  (toEthLibPreset p).NUMBER_OF_COLUMNS.toNat

theorem numberOfColumns_eq : ∀ p : Preset, numberOfColumns p = 128
  | .mainnet => by decide
  | .minimal => by decide

/-- Construct an `EthLib.Consensus.Config` carrying `NUMBER_OF_CUSTODY_GROUPS` from memory. -/
def configAt (m : Memory) (a : Nat) : EthLib.Consensus.Config :=
  { EthLib.Consensus.Config.mainnet with
    NUMBER_OF_CUSTODY_GROUPS := UInt64.ofNat (u64At m (a + numberOfCustodyGroupsOffset)) }

/-- `NUMBER_OF_CUSTODY_GROUPS` read from `Config`. -/
def custodyGroups (m : Memory) (a : Args) : Nat :=
  u64At m (a.config + numberOfCustodyGroupsOffset)

theorem custodyGroups_lt (m : Memory) (a : Args) : custodyGroups m a < 2 ^ 64 :=
  u64At_lt m _

/-- `custody_group` read from memory. -/
def custodyGroupVal (m : Memory) (a : Args) : Nat :=
  u64At m a.custodyGroup

theorem custodyGroupVal_lt (m : Memory) (a : Args) : custodyGroupVal m a < 2 ^ 64 :=
  u64At_lt m _

/-- Expected column indices list `[groups * 0 + group, groups * 1 + group, ...]`. -/
def expectedCols (groups group : Nat) : List Nat :=
  (List.range (128 / groups)).map fun i => groups * i + group

theorem expectedCols_length (groups group : Nat) :
    (expectedCols groups group).length = 128 / groups := by
  simp [expectedCols]

theorem expectedCols_getElem {groups group : Nat} (i : Nat) (hi : i < 128 / groups) :
    (expectedCols groups group)[i]'(by rw [expectedCols_length]; exact hi) = groups * i + group := by
  simp [expectedCols]

theorem expectedCols_lt {groups group : Nat} (hlt : group < groups)
    {x : Nat} (hx : x ∈ expectedCols groups group) : x < 128 := by
  simp only [expectedCols, List.mem_map, List.mem_range] at hx
  rcases hx with ⟨i, hi, rfl⟩
  have hm : groups * i + groups ≤ groups * (128 / groups) := by
    have hle : i + 1 ≤ 128 / groups := hi
    calc
      groups * i + groups = groups * (i + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ ≤ groups * (128 / groups) := Nat.mul_le_mul_left groups hle
  have hmul : groups * (128 / groups) ≤ 128 := Nat.mul_div_le 128 groups
  omega

/-- EthLib reference result for `lantern_compute_columns_for_custody_group`. -/
@[irreducible] def ref (m : Memory) (a : Args) :
    Except EthLib.Consensus.DataAvailability.CustodyError (List Nat) :=
  (EthLib.Consensus.DataAvailability.computeColumnsForCustodyGroup
    (configAt m a.config) (toEthLibPreset a.preset) (UInt64.ofNat (custodyGroupVal m a))).map
    (List.map UInt64.toNat)

private theorem uint64_ofNat_toNat_eq (n : Nat) (h : n < 2 ^ 64) :
    (UInt64.ofNat n).toNat = n := by
  simp [Nat.mod_eq_of_lt h]

private theorem ethlib_numberOfColumns_eq (p : Preset) :
    (toEthLibPreset p).NUMBER_OF_COLUMNS = (128 : UInt64) := by
  cases p <;> decide

theorem ref_eq_error (m : Memory) (a : Args)
    (hge : custodyGroups m a ≤ custodyGroupVal m a) :
    ref m a = .error (.groupOutOfRange (UInt64.ofNat (custodyGroupVal m a))) := by
  unfold ref EthLib.Consensus.DataAvailability.computeColumnsForCustodyGroup
  have hcfg : (configAt m a.config).NUMBER_OF_CUSTODY_GROUPS = UInt64.ofNat (custodyGroups m a) := rfl
  rw [hcfg]
  have hnlt : ¬(UInt64.ofNat (custodyGroupVal m a) < UInt64.ofNat (custodyGroups m a)) := by
    intro hlt
    have hlt' : (UInt64.ofNat (custodyGroupVal m a)).toNat < (UInt64.ofNat (custodyGroups m a)).toNat := hlt
    rw [uint64_ofNat_toNat_eq _ (custodyGroupVal_lt m a),
        uint64_ofNat_toNat_eq _ (custodyGroups_lt m a)] at hlt'
    omega
  simp only [hnlt, ↓reduceIte, Except.map]

theorem ref_eq_ok (m : Memory) (a : Args)
    (hlt : custodyGroupVal m a < custodyGroups m a) :
    ref m a = .ok (expectedCols (custodyGroups m a) (custodyGroupVal m a)) := by
  unfold ref EthLib.Consensus.DataAvailability.computeColumnsForCustodyGroup
  have hcfg : (configAt m a.config).NUMBER_OF_CUSTODY_GROUPS = UInt64.ofNat (custodyGroups m a) := rfl
  rw [hcfg, ethlib_numberOfColumns_eq a.preset]
  have hltU : UInt64.ofNat (custodyGroupVal m a) < UInt64.ofNat (custodyGroups m a) := by
    change (UInt64.ofNat (custodyGroupVal m a)).toNat < (UInt64.ofNat (custodyGroups m a)).toNat
    rw [uint64_ofNat_toNat_eq _ (custodyGroupVal_lt m a),
        uint64_ofNat_toNat_eq _ (custodyGroups_lt m a)]
    exact hlt
  simp only [hltU, ↓reduceIte, Except.map]
  congr 1
  have hdiv : ((128 : UInt64) / UInt64.ofNat (custodyGroups m a)).toNat =
      128 / custodyGroups m a := by
    change ((128#64 : BitVec 64) / (UInt64.ofNat (custodyGroups m a)).toBitVec).toNat = _
    rw [BitVec.toNat_udiv]
    change 128 % 2 ^ 64 / (UInt64.ofNat (custodyGroups m a)).toNat = _
    rw [uint64_ofNat_toNat_eq _ (custodyGroups_lt m a)]
  rw [hdiv, List.map_map]
  unfold expectedCols
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  have hlt128 : custodyGroups m a * i + custodyGroupVal m a < 128 :=
    expectedCols_lt hlt (by simp only [expectedCols, List.mem_map, List.mem_range]; exact ⟨i, hi, rfl⟩)
  have hlt64 : custodyGroups m a * i + custodyGroupVal m a < 2 ^ 64 := by omega
  have hi64 : i < 2 ^ 64 := by
    have hdivle : 128 / custodyGroups m a ≤ 128 := Nat.div_le_self 128 _
    omega
  simp only [Function.comp]
  change (UInt64.ofNat (custodyGroups m a) * UInt64.ofNat i + UInt64.ofNat (custodyGroupVal m a)).toNat =
    custodyGroups m a * i + custodyGroupVal m a
  change ((BitVec.ofNat 64 (custodyGroups m a) * BitVec.ofNat 64 i +
    BitVec.ofNat 64 (custodyGroupVal m a))).toNat = _
  rw [BitVec.toNat_add, BitVec.toNat_mul,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (custodyGroups_lt m a),
      Nat.mod_eq_of_lt hi64,
      Nat.mod_eq_of_lt (custodyGroupVal_lt m a),
      Nat.mod_eq_of_lt (by omega : custodyGroups m a * i < 2 ^ 64),
      Nat.mod_eq_of_lt hlt64]

/-- Caller must:
- Call on `fulu` or `gloas` fork.
- `custody_group`, `config`, and `out` are 8-byte aligned and non-wrapping (`Fits`).
- `out` has a valid 8-byte size header (`8 ≤ listSize m a.out`) describing its accessible extent.
- `out` is byte-disjoint from `custody_group` and `config`. -/
def entry (m : Memory) (a : Args) : Prop :=
  (a.fork = .fulu ∨ a.fork = .gloas) ∧
  a.custodyGroup % 8 = 0 ∧ Fits a.custodyGroup 8 ∧
  a.config % 8 = 0 ∧ Fits a.config configSize ∧
  a.out % 8 = 0 ∧ 8 ≤ listSize m a.out ∧ Fits a.out (listSize m a.out) ∧
  Apart a.out (listSize m a.out) a.custodyGroup 8 ∧
  Apart a.out (listSize m a.out) a.config configSize

/-- Declared readable footprint: `custody_group`, `config`, and `out`'s 8-byte `size` header. -/
def readable (_ : Memory) (a : Args) (p : Address) : Prop :=
  Within a.custodyGroup 8 p ∨ Within a.config configSize p ∨ Within a.out 8 p

/-- Declared writable footprint: `out` buffer `[out, out + out.size)`. -/
def writable (m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.out (listSize m a.out) p

/-- Sufficient capacity: `out.size ≥ 24 + 8 * (NUMBER_OF_COLUMNS // NUMBER_OF_CUSTODY_GROUPS)`. -/
def sufficient (m : Memory) (a : Args) : Prop :=
  24 + 8 * (numberOfColumns a.preset / custodyGroups m a) ≤ listSize m a.out

/-- Reference behaviour matching `EthLib.Consensus.DataAvailability.computeColumnsForCustodyGroup`
and `docs/reference/networking.md`. -/
def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  match ref m a with
  | .error (.groupOutOfRange _) => status = Status.INVALID_CUSTODY_GROUP
  | .error _ => False
  | .ok cols =>
    if listSize m a.out < 24 + 8 * cols.length then
      status = Status.BUFFER_TOO_SMALL
    else
      status = Status.OK ∧
      HoldsU64 m' a.out (listSize m a.out) ∧
      listOffset m' a.out = 24 ∧
      listCount m' a.out = cols.length ∧
      ∀ i : Fin cols.length, HoldsU64 m' (a.out + 24 + 8 * i.val) cols[i]

theorem result_invalid {m : Memory} {a : Args} {status : Nat} {m' : Memory}
    (hge : custodyGroups m a ≤ custodyGroupVal m a) :
    result m a status m' ↔ status = Status.INVALID_CUSTODY_GROUP := by
  unfold result
  rw [ref_eq_error m a hge]

theorem result_tooSmall {m : Memory} {a : Args} {status : Nat} {m' : Memory}
    (hlt : custodyGroupVal m a < custodyGroups m a)
    (hsmall : listSize m a.out < 24 + 8 * (128 / custodyGroups m a)) :
    result m a status m' ↔ status = Status.BUFFER_TOO_SMALL := by
  unfold result
  rw [ref_eq_ok m a hlt]
  dsimp only
  simp only [expectedCols_length, hsmall, ↓reduceIte]

theorem result_ok {m : Memory} {a : Args} {status : Nat} {m' : Memory}
    (hlt : custodyGroupVal m a < custodyGroups m a)
    (hlarge : 24 + 8 * (128 / custodyGroups m a) ≤ listSize m a.out) :
    result m a status m' ↔
      status = Status.OK ∧
      HoldsU64 m' a.out (listSize m a.out) ∧
      listOffset m' a.out = 24 ∧
      listCount m' a.out = (expectedCols (custodyGroups m a) (custodyGroupVal m a)).length ∧
      ∀ i : Fin (expectedCols (custodyGroups m a) (custodyGroupVal m a)).length,
        HoldsU64 m' (a.out + 24 + 8 * i.val) (expectedCols (custodyGroups m a) (custodyGroupVal m a))[i] := by
  unfold result
  rw [ref_eq_ok m a hlt]
  dsimp only
  have hnl : ¬(listSize m a.out < 24 + 8 * (128 / custodyGroups m a)) := by omega
  simp only [expectedCols_length, hnl, ↓reduceIte]

/-- Documented stack bound per ISA (`docs/reference/networking.md`). -/
def stackBytes : Isa → Nat
  | .x86_64 => 8
  | .arm64 => 0
  | .riscv64 => 0

/-- ISA-independent contract for `lantern_compute_columns_for_custody_group`. -/
def spec : Spec Args where
  name := "lantern_compute_columns_for_custody_group"
  entry := entry
  readable := readable
  writable := writable
  state _ _ _ := False
  resourceFootprint _ _ _ := False
  result := result
  sufficient := sufficient
  secret _ _ _ := False
  callees := []
  effects _ _ _ effs := effs = []
  stackBound isa _ _ := stackBytes isa

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a s m' _ hs hres
  dsimp only [spec] at hs hres
  change 24 + 8 * (numberOfColumns a.preset / custodyGroups m a) ≤ listSize m a.out at hs
  rw [numberOfColumns_eq] at hs
  by_cases hlt : custodyGroupVal m a < custodyGroups m a
  · rw [result_ok hlt hs] at hres
    rw [hres.1]; decide
  · have hge : custodyGroups m a ≤ custodyGroupVal m a := Nat.le_of_not_lt hlt
    rw [result_invalid hge] at hres
    rw [hres]; decide

end Lantern.Reference.ComputeColumnsForCustodyGroup
