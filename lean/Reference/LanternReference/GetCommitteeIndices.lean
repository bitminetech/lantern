import LanternReference.Common
import EthLib.Consensus.Accessors

/-!
EthLib-backed reference and ISA-independent contract for `lantern_get_committee_indices`
(`docs/reference/block-processing.md`, `EthLib.Consensus.getCommitteeIndices`).

Role: L1. Leaf function (`<fork>.o`, electra..gloas × 2 presets). Status `LANTERN_OK` (0) always.
Arguments: `(committee_bits, out)` where `committee_bits` points to a
`Bitvector[MAX_COMMITTEES_PER_SLOT]` buffer (`8` bytes mainnet, `1` byte minimal) and `out`
points to an `IndexList` buffer with room for at least `MAX_COMMITTEES_PER_SLOT` entries
(`24 + 8 * MAX_COMMITTEES_PER_SLOT` bytes: `536` mainnet, `56` minimal).
-/
namespace Lantern.Reference.GetCommitteeIndices

open Lantern.Reference Lantern.Contract Lantern.Models

/-- ABI and preset arguments of `lantern_get_committee_indices(committee_bits, out)`. -/
structure Args where
  preset : Preset
  committeeBits : Nat
  out : Nat
  deriving DecidableEq, Repr

/-- Pointer arguments in core ABI order. -/
def argsList (a : Args) : List Nat := [a.committeeBits, a.out]

/-- Map `Lantern.Models.Preset` to `EthLib.Consensus.Preset`. -/
def toEthLibPreset : Preset → EthLib.Consensus.Preset
  | .mainnet => EthLib.Consensus.Preset.mainnet
  | .minimal => EthLib.Consensus.Preset.minimal

/-- `MAX_COMMITTEES_PER_SLOT` from `EthLib.Consensus.Preset`. -/
def maxCommitteesPerSlot (p : Preset) : Nat :=
  (toEthLibPreset p).MAX_COMMITTEES_PER_SLOT.toNat

theorem maxCommitteesPerSlot_eq : ∀ p : Preset,
    maxCommitteesPerSlot p = match p with | .mainnet => 64 | .minimal => 4
  | .mainnet => by decide
  | .minimal => by decide

/-- Byte size of `Bitvector[MAX_COMMITTEES_PER_SLOT]` (`CommitteeBits__mem`). -/
def committeeBitsBytes (p : Preset) : Nat :=
  (maxCommitteesPerSlot p + 7) / 8

theorem committeeBitsBytes_eq : ∀ p : Preset,
    committeeBitsBytes p = match p with | .mainnet => 8 | .minimal => 1
  | .mainnet => by decide
  | .minimal => by decide

/-- Minimum byte size of an `IndexList` holding up to `MAX_COMMITTEES_PER_SLOT` u64 entries. -/
def outMinBytes (p : Preset) : Nat :=
  24 + 8 * maxCommitteesPerSlot p

theorem outMinBytes_eq : ∀ p : Preset,
    outMinBytes p = match p with | .mainnet => 536 | .minimal => 56
  | .mainnet => by decide
  | .minimal => by decide

/-- Bit `idx` of the SSZ bitvector stored at address `a` in memory `m`. -/
def bitAt (m : Memory) (a idx : Nat) : Bool :=
  (m (addr (a + idx / 8))).getLsbD (idx % 8)

/-- Reconstruct an `EthLib.Serialization.Ssz.Bitvector (maxCommitteesPerSlot p)` from memory `m` at `a`. -/
def bitvectorAt (p : Preset) (m : Memory) (a : Nat) :
    EthLib.Serialization.Ssz.Bitvector (maxCommitteesPerSlot p) where
  bits := Vector.ofFn fun i : Fin (maxCommitteesPerSlot p) => bitAt m a i.val

/-- EthLib reference list of set committee indices (`EthLib.Consensus.getCommitteeIndices`). -/
def ref (p : Preset) (m : Memory) (a : Nat) : List EthLib.Consensus.CommitteeIndex :=
  EthLib.Consensus.getCommitteeIndices (bitvectorAt p m a)

/-- Recursive bit-collection helper matching the assembly scan `[start, start + count)`. -/
def collectIndices (m : Memory) (a : Nat) : Nat → Nat → List Nat
  | _, 0 => []
  | start, count + 1 =>
    if bitAt m a start then start :: collectIndices m a (start + 1) count
    else collectIndices m a (start + 1) count

theorem collectIndices_append (m : Memory) (a start k₁ k₂ : Nat) :
    collectIndices m a start (k₁ + k₂) =
      collectIndices m a start k₁ ++ collectIndices m a (start + k₁) k₂ := by
  induction k₁ generalizing start with
  | zero => simp [collectIndices]
  | succ k₁ ih =>
    rw [show (k₁ + 1) + k₂ = (k₁ + k₂) + 1 by omega]
    simp only [collectIndices]
    have hih := ih (start + 1)
    rw [show start + 1 + k₁ = start + (k₁ + 1) by omega] at hih
    by_cases hb : bitAt m a start
    · simp only [hb, ↓reduceIte, List.cons_append]
      rw [hih]
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]
      exact hih

private theorem filterMap_zipIdx_ofFn_shift (m : Memory) (a : Nat) :
    ∀ n start,
      ((List.ofFn fun i : Fin n => bitAt m a (start + i.val)).zipIdx start).filterMap
        (fun (bit, index) => if bit then some index.toUInt64 else none) =
      (collectIndices m a start n).map Nat.toUInt64
  | 0, _ => by simp [collectIndices]
  | n + 1, start => by
    rw [List.ofFn_succ, List.zipIdx_cons, List.filterMap_cons]
    simp only [Fin.val_zero, Nat.add_zero, Fin.val_succ, collectIndices]
    have hshift :
        (List.ofFn fun i : Fin n => bitAt m a (start + (i.val + 1))) =
        (List.ofFn fun i : Fin n => bitAt m a ((start + 1) + i.val)) := by
      apply List.ext_getElem
      · simp
      · intro j _ _
        simp [Nat.add_assoc, Nat.add_comm j 1]
    have ih := filterMap_zipIdx_ofFn_shift m a n (start + 1)
    rw [← hshift] at ih
    by_cases hb : bitAt m a start
    · simp only [hb, ↓reduceIte, List.map_cons]
      exact congrArg (start.toUInt64 :: ·) ih
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]
      exact ih

theorem collectIndices_map_eq_ref (p : Preset) (m : Memory) (a : Nat) :
    (collectIndices m a 0 (maxCommitteesPerSlot p)).map Nat.toUInt64 = ref p m a := by
  unfold ref EthLib.Consensus.getCommitteeIndices bitvectorAt
  dsimp only
  rw [Vector.toList_ofFn]
  have h := filterMap_zipIdx_ofFn_shift m a (maxCommitteesPerSlot p) 0
  simp only [Nat.zero_add] at h
  exact h.symm

theorem collectIndices_length_le (m : Memory) (a start count : Nat) :
    (collectIndices m a start count).length ≤ count := by
  induction count generalizing start with
  | zero => simp [collectIndices]
  | succ count ih =>
    simp only [collectIndices]
    have h := ih (start + 1)
    split <;> simp <;> omega

theorem collectIndices_mem_bounds (m : Memory) (a start count x : Nat)
    (hx : x ∈ collectIndices m a start count) :
    start ≤ x ∧ x < start + count := by
  induction count generalizing start with
  | zero => simp [collectIndices] at hx
  | succ count ih =>
    simp only [collectIndices] at hx
    split at hx
    · simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · omega
      · have h := ih (start + 1) hx; omega
    · have h := ih (start + 1) hx; omega

theorem ref_length_le (p : Preset) (m : Memory) (a : Nat) :
    (ref p m a).length ≤ maxCommitteesPerSlot p := by
  rw [← collectIndices_map_eq_ref, List.length_map]
  exact collectIndices_length_le m a 0 (maxCommitteesPerSlot p)

theorem ref_toNat_eq_collectIndices (p : Preset) (m : Memory) (a : Nat) :
    (ref p m a).map UInt64.toNat = collectIndices m a 0 (maxCommitteesPerSlot p) := by
  rw [← collectIndices_map_eq_ref, List.map_map]
  have hmem : ∀ x ∈ collectIndices m a 0 (maxCommitteesPerSlot p), x < 2 ^ 64 := by
    intro x hx
    have hbd := collectIndices_mem_bounds m a 0 (maxCommitteesPerSlot p) x hx
    have hmax : maxCommitteesPerSlot p ≤ 64 := by cases p <;> decide
    omega
  calc
    (collectIndices m a 0 (maxCommitteesPerSlot p)).map (UInt64.toNat ∘ Nat.toUInt64)
        = (collectIndices m a 0 (maxCommitteesPerSlot p)).map id := by
          apply List.map_congr_left
          intro x hx
          have hxlt := hmem x hx
          simp [Function.comp, Nat.toUInt64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hxlt]
    _ = collectIndices m a 0 (maxCommitteesPerSlot p) := List.map_id _

/-- Caller must:
- `out` is 8-byte aligned (`out % 8 = 0`).
- `committee_bits` fits below `2^64` for `committeeBitsBytes a.preset` bytes (`8` mainnet, `1` minimal).
- `out` fits below `2^64` for `outMinBytes a.preset` bytes (`536` mainnet, `56` minimal).
- `committee_bits` and `out` are byte-disjoint. -/
def entry (_ : Memory) (a : Args) : Prop :=
  a.out % 8 = 0 ∧
  Fits a.committeeBits (committeeBitsBytes a.preset) ∧
  Fits a.out (outMinBytes a.preset) ∧
  Apart a.committeeBits (committeeBitsBytes a.preset) a.out (outMinBytes a.preset)

/-- Declared readable footprint: the `committee_bits` bitvector bytes. -/
def readable (_ : Memory) (a : Args) (p : Address) : Prop :=
  Within a.committeeBits (committeeBitsBytes a.preset) p

/-- Declared writable footprint: the `out` `IndexList` buffer (`24 + 8 * MAX_COMMITTEES_PER_SLOT` bytes). -/
def writable (_ : Memory) (a : Args) (p : Address) : Prop :=
  Within a.out (outMinBytes a.preset) p

/-- Reference behaviour: always returns `LANTERN_OK` (`0`), preserves `out.size`,
sets `out.offset := 24`, sets `out.count := indices.length`, and writes each index in
`EthLib.Consensus.getCommitteeIndices` as an 8-byte little-endian `u64` at `out + 24 + 8 * i`. -/
def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧
  let indices := ref a.preset m a.committeeBits
  HoldsU64 m' a.out (u64At m a.out) ∧
  listOffset m' a.out = 24 ∧
  listCount m' a.out = indices.length ∧
  ∀ i : Fin indices.length, HoldsU64 m' (a.out + 24 + 8 * i.val) indices[i].toNat

/-- Documented stack bound per ISA (`docs/reference/block-processing.md`). -/
def stackBytes : Isa → Nat
  | .x86_64 => 8
  | .arm64 => 0
  | .riscv64 => 0

/-- Function contract for `lantern_get_committee_indices` (`ARCHITECTURE.md` section 8). -/
def spec : Spec Args where
  name := "lantern_get_committee_indices"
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
  rw [hres.1]
  decide

end Lantern.Reference.GetCommitteeIndices
