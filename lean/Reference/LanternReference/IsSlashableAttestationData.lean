import EthLib.Consensus.Transition.Block
import LanternReference.Common

/-!
EthLib-backed reference and ISA-independent `Lantern.Contract.Spec` for
`lantern_is_slashable_attestation_data` (`docs/reference/block-processing.md`, `Role: L1`,
`ARCHITECTURE.md` sections 3, 6, 8).
-/
namespace Lantern.Reference.IsSlashableAttestationData

open Lantern.Reference
open Lantern.Contract
open Lantern.Models

/-- Field byte offsets and size of `AttestationData` (`include/types.inc`, 128 bytes). -/
def ATTESTATION_DATA_SLOT_OFFSET : Nat := 0
def ATTESTATION_DATA_INDEX_OFFSET : Nat := 8
def ATTESTATION_DATA_BEACON_BLOCK_ROOT_OFFSET : Nat := 16
def ATTESTATION_DATA_SOURCE_EPOCH_OFFSET : Nat := 48
def ATTESTATION_DATA_SOURCE_ROOT_OFFSET : Nat := 56
def ATTESTATION_DATA_TARGET_EPOCH_OFFSET : Nat := 88
def ATTESTATION_DATA_TARGET_ROOT_OFFSET : Nat := 96
def ATTESTATION_DATA_BYTES : Nat := 128

/-- ABI pointer arguments for `lantern_is_slashable_attestation_data(data_1, data_2, out)`. -/
structure Args where
  data1 : Nat
  data2 : Nat
  out : Nat
  deriving DecidableEq, Repr

/-- Pointer arguments in signature order (`data_1`, `data_2`, `out`). -/
def argsList (a : Args) : List Nat := [a.data1, a.data2, a.out]

/-- `n` consecutive bytes starting at `a` as a `Vector UInt8 n`. -/
def vectorBytesAt (m : Memory) (a n : Nat) : Vector UInt8 n :=
  Vector.ofFn fun i => byteAt m (a + i.val)

/-- Decode a portable 40-byte `Checkpoint` (`epoch`, `root`) at `a` (`include/types.inc`). -/
def checkpointAt (m : Memory) (a : Nat) : EthLib.Consensus.Checkpoint :=
  { epoch := UInt64.ofNat (u64At m a)
    root := vectorBytesAt m (a + 8) 32 }

/-- Decode a portable 128-byte `AttestationData` at `a` (`include/types.inc`). -/
def attestationDataAt (m : Memory) (a : Nat) : EthLib.Consensus.AttestationData :=
  { slot := UInt64.ofNat (u64At m (a + ATTESTATION_DATA_SLOT_OFFSET))
    index := UInt64.ofNat (u64At m (a + ATTESTATION_DATA_INDEX_OFFSET))
    beaconBlockRoot := vectorBytesAt m (a + ATTESTATION_DATA_BEACON_BLOCK_ROOT_OFFSET) 32
    source := checkpointAt m (a + ATTESTATION_DATA_SOURCE_EPOCH_OFFSET)
    target := checkpointAt m (a + ATTESTATION_DATA_TARGET_EPOCH_OFFSET) }

/-- EthLib reference predicate `EthLib.Consensus.isSlashableAttestationData`. -/
def ref (m : Memory) (a : Args) : Bool :=
  EthLib.Consensus.isSlashableAttestationData
    (attestationDataAt m a.data1)
    (attestationDataAt m a.data2)

/-- Whether all 16 64-bit words of `AttestationData` at `a1` and `a2` agree. -/
def wordsEqual (m : Memory) (a1 a2 : Nat) : Bool :=
  (List.range 16).all fun i => u64At m (a1 + 8 * i) == u64At m (a2 + 8 * i)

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

private theorem readLE_inj (m : Memory) (a b : Nat) :
    ∀ w, readLE m a w = readLE m b w → ∀ i < w, m (addr (a + i)) = m (addr (b + i))
  | 0, _, _, hi => by omega
  | w + 1, heq, i, hi => by
    have ih := readLE_inj m (a + 1) (b + 1) w
    have hb1 : (byteAt m a).toNat < 256 := (byteAt m a).toBitVec.isLt
    have hb2 : (byteAt m b).toNat < 256 := (byteAt m b).toBitVec.isLt
    simp only [readLE] at heq
    have hhead : (byteAt m a).toNat = (byteAt m b).toNat := by omega
    have htail : readLE m (a + 1) w = readLE m (b + 1) w := by omega
    cases i with
    | zero =>
      simp only [Nat.add_zero]
      exact congrArg UInt8.toBitVec (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hhead))
    | succ j =>
      have hj := ih htail j (by omega)
      rwa [show a + (j + 1) = (a + 1) + j by omega, show b + (j + 1) = (b + 1) + j by omega]

private theorem readLE_congr (m : Memory) (a b : Nat) :
    ∀ w, (∀ i < w, m (addr (a + i)) = m (addr (b + i))) → readLE m a w = readLE m b w
  | 0, _ => rfl
  | w + 1, h => by
    have h0 : m (addr a) = m (addr b) := by simpa using h 0 (by omega)
    have hb : byteAt m a = byteAt m b := UInt8.eq_of_toBitVec_eq h0
    have htail : readLE m (a + 1) w = readLE m (b + 1) w :=
      readLE_congr m (a + 1) (b + 1) w fun i hi => by
        have hi' := h (i + 1) (by omega)
        rwa [show a + (i + 1) = (a + 1) + i by omega,
             show b + (i + 1) = (b + 1) + i by omega] at hi'
    simp [readLE, hb, htail]

private theorem vectorBytesAt_eq_of_bytes (m : Memory) (a1 a2 n : Nat)
    (h : ∀ j < n, m (addr (a1 + j)) = m (addr (a2 + j))) :
    vectorBytesAt m a1 n = vectorBytesAt m a2 n := by
  apply Vector.ext
  intro j hj
  simp only [vectorBytesAt, Vector.getElem_ofFn]
  exact UInt8.eq_of_toBitVec_eq (h j hj)

private theorem vectorBytesAt_bytes (m : Memory) (a1 a2 n : Nat)
    (heq : vectorBytesAt m a1 n = vectorBytesAt m a2 n) :
    ∀ j < n, m (addr (a1 + j)) = m (addr (a2 + j)) := by
  intro j hj
  have h1 := congrArg (fun (v : Vector UInt8 n) => v[j]'hj) heq
  simp only [vectorBytesAt, Vector.getElem_ofFn] at h1
  exact congrArg UInt8.toBitVec h1

private theorem u64At_ofNat_eq_iff (m : Memory) (a1 a2 : Nat) :
    UInt64.ofNat (u64At m a1) = UInt64.ofNat (u64At m a2) ↔ u64At m a1 = u64At m a2 := by
  have h1 := u64At_lt m a1
  have h2 := u64At_lt m a2
  constructor
  · intro heq
    have ht := congrArg UInt64.toNat heq
    rwa [UInt64.toNat_ofNat_of_lt' h1, UInt64.toNat_ofNat_of_lt' h2] at ht
  · intro heq; rw [heq]

theorem attestationDataAt_eq_iff_bytes (m : Memory) (a1 a2 : Nat) :
    attestationDataAt m a1 = attestationDataAt m a2 ↔
      ∀ k < 128, m (addr (a1 + k)) = m (addr (a2 + k)) := by
  constructor
  · intro heq k hk
    dsimp only [attestationDataAt, checkpointAt, ATTESTATION_DATA_SLOT_OFFSET,
      ATTESTATION_DATA_INDEX_OFFSET, ATTESTATION_DATA_BEACON_BLOCK_ROOT_OFFSET,
      ATTESTATION_DATA_SOURCE_EPOCH_OFFSET, ATTESTATION_DATA_TARGET_EPOCH_OFFSET] at heq
    injection heq with hslot_u hidx_u hbbr_eq hsrc_eq htgt_eq
    injection hsrc_eq with hse_u hsr_eq
    injection htgt_eq with hte_u htr_eq
    have hslot := (u64At_ofNat_eq_iff m (a1 + 0) (a2 + 0)).mp hslot_u
    have hidx := (u64At_ofNat_eq_iff m (a1 + 8) (a2 + 8)).mp hidx_u
    have hbbr := vectorBytesAt_bytes m (a1 + 16) (a2 + 16) 32 hbbr_eq
    have hse := (u64At_ofNat_eq_iff m (a1 + 48) (a2 + 48)).mp hse_u
    have hsr := vectorBytesAt_bytes m (a1 + 48 + 8) (a2 + 48 + 8) 32 hsr_eq
    have hte := (u64At_ofNat_eq_iff m (a1 + 88) (a2 + 88)).mp hte_u
    have htr := vectorBytesAt_bytes m (a1 + 88 + 8) (a2 + 88 + 8) 32 htr_eq
    by_cases h0 : k < 8
    · simpa using readLE_inj m (a1 + 0) (a2 + 0) 8 hslot k h0
    · by_cases h1 : k < 16
      · have he := readLE_inj m (a1 + 8) (a2 + 8) 8 hidx (k - 8) (by omega)
        rwa [show a1 + 8 + (k - 8) = a1 + k by omega,
             show a2 + 8 + (k - 8) = a2 + k by omega] at he
      · by_cases h2 : k < 48
        · have he := hbbr (k - 16) (by omega)
          rwa [show a1 + 16 + (k - 16) = a1 + k by omega,
               show a2 + 16 + (k - 16) = a2 + k by omega] at he
        · by_cases h3 : k < 56
          · have he := readLE_inj m (a1 + 48) (a2 + 48) 8 hse (k - 48) (by omega)
            rwa [show a1 + 48 + (k - 48) = a1 + k by omega,
                 show a2 + 48 + (k - 48) = a2 + k by omega] at he
          · by_cases h4 : k < 88
            · have he := hsr (k - 56) (by omega)
              rwa [show a1 + 48 + 8 + (k - 56) = a1 + k by omega,
                   show a2 + 48 + 8 + (k - 56) = a2 + k by omega] at he
            · by_cases h5 : k < 96
              · have he := readLE_inj m (a1 + 88) (a2 + 88) 8 hte (k - 88) (by omega)
                rwa [show a1 + 88 + (k - 88) = a1 + k by omega,
                     show a2 + 88 + (k - 88) = a2 + k by omega] at he
              · have he := htr (k - 96) (by omega)
                rwa [show a1 + 88 + 8 + (k - 96) = a1 + k by omega,
                     show a2 + 88 + 8 + (k - 96) = a2 + k by omega] at he
  · intro hb
    have hslot : u64At m (a1 + 0) = u64At m (a2 + 0) :=
      readLE_congr m (a1 + 0) (a2 + 0) 8 fun i hi => by simpa using hb i (by omega)
    have hidx : u64At m (a1 + 8) = u64At m (a2 + 8) :=
      readLE_congr m (a1 + 8) (a2 + 8) 8 fun i hi => by
        rw [Nat.add_assoc, Nat.add_assoc]; exact hb (8 + i) (by omega)
    have hbbr : vectorBytesAt m (a1 + 16) 32 = vectorBytesAt m (a2 + 16) 32 :=
      vectorBytesAt_eq_of_bytes m (a1 + 16) (a2 + 16) 32 fun j hj => by
        rw [Nat.add_assoc, Nat.add_assoc]; exact hb (16 + j) (by omega)
    have hse : u64At m (a1 + 48) = u64At m (a2 + 48) :=
      readLE_congr m (a1 + 48) (a2 + 48) 8 fun i hi => by
        rw [Nat.add_assoc, Nat.add_assoc]; exact hb (48 + i) (by omega)
    have hsr : vectorBytesAt m (a1 + 56) 32 = vectorBytesAt m (a2 + 56) 32 :=
      vectorBytesAt_eq_of_bytes m (a1 + 56) (a2 + 56) 32 fun j hj => by
        rw [Nat.add_assoc, Nat.add_assoc]; exact hb (56 + j) (by omega)
    have hte : u64At m (a1 + 88) = u64At m (a2 + 88) :=
      readLE_congr m (a1 + 88) (a2 + 88) 8 fun i hi => by
        rw [Nat.add_assoc, Nat.add_assoc]; exact hb (88 + i) (by omega)
    have htr : vectorBytesAt m (a1 + 96) 32 = vectorBytesAt m (a2 + 96) 32 :=
      vectorBytesAt_eq_of_bytes m (a1 + 96) (a2 + 96) 32 fun j hj => by
        rw [Nat.add_assoc, Nat.add_assoc]; exact hb (96 + j) (by omega)
    simp only [attestationDataAt, checkpointAt, ATTESTATION_DATA_SLOT_OFFSET,
      ATTESTATION_DATA_INDEX_OFFSET, ATTESTATION_DATA_BEACON_BLOCK_ROOT_OFFSET,
      ATTESTATION_DATA_SOURCE_EPOCH_OFFSET, ATTESTATION_DATA_TARGET_EPOCH_OFFSET]
    rw [hslot, hidx, hbbr, hse, hsr, hte, htr]

theorem attestationDataAt_eq_iff_words (m : Memory) (a1 a2 : Nat) :
    attestationDataAt m a1 = attestationDataAt m a2 ↔
      ∀ i < 16, u64At m (a1 + 8 * i) = u64At m (a2 + 8 * i) := by
  rw [attestationDataAt_eq_iff_bytes]
  constructor
  · intro hb i hi
    exact readLE_congr m (a1 + 8 * i) (a2 + 8 * i) 8 fun j hj => by
      rw [Nat.add_assoc, Nat.add_assoc]; exact hb (8 * i + j) (by omega)
  · intro hw k hk
    have hq : k / 8 < 16 := by omega
    have hr : k % 8 < 8 := by omega
    have he := readLE_inj m (a1 + 8 * (k / 8)) (a2 + 8 * (k / 8)) 8 (hw (k / 8) hq) (k % 8) hr
    rwa [show a1 + 8 * (k / 8) + k % 8 = a1 + k by omega,
         show a2 + 8 * (k / 8) + k % 8 = a2 + k by omega] at he

theorem wordsEqual_eq_true_iff (m : Memory) (a1 a2 : Nat) :
    wordsEqual m a1 a2 = true ↔ ∀ i < 16, u64At m (a1 + 8 * i) = u64At m (a2 + 8 * i) := by
  simp [wordsEqual, List.all_eq_true, List.mem_range]

theorem wordsEqual_eq_false_of_ne (m : Memory) (a1 a2 i : Nat) (hi : i < 16)
    (hne : u64At m (a1 + 8 * i) ≠ u64At m (a2 + 8 * i)) :
    wordsEqual m a1 a2 = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  exact hne ((wordsEqual_eq_true_iff m a1 a2).mp h i hi)

theorem ref_eq (m : Memory) (a : Args) :
    ref m a =
      ((!(wordsEqual m a.data1 a.data2) &&
        decide (u64At m (a.data1 + ATTESTATION_DATA_TARGET_EPOCH_OFFSET) =
                u64At m (a.data2 + ATTESTATION_DATA_TARGET_EPOCH_OFFSET))) ||
       (decide (u64At m (a.data1 + ATTESTATION_DATA_SOURCE_EPOCH_OFFSET) <
                u64At m (a.data2 + ATTESTATION_DATA_SOURCE_EPOCH_OFFSET)) &&
        decide (u64At m (a.data2 + ATTESTATION_DATA_TARGET_EPOCH_OFFSET) <
                u64At m (a.data1 + ATTESTATION_DATA_TARGET_EPOCH_OFFSET)))) := by
  unfold ref EthLib.Consensus.isSlashableAttestationData
  have hs1 := u64At_lt m (a.data1 + ATTESTATION_DATA_SOURCE_EPOCH_OFFSET)
  have hs2 := u64At_lt m (a.data2 + ATTESTATION_DATA_SOURCE_EPOCH_OFFSET)
  have ht1 := u64At_lt m (a.data1 + ATTESTATION_DATA_TARGET_EPOCH_OFFSET)
  have ht2 := u64At_lt m (a.data2 + ATTESTATION_DATA_TARGET_EPOCH_OFFSET)
  have hne : (attestationDataAt m a.data1 != attestationDataAt m a.data2) =
      !(wordsEqual m a.data1 a.data2) := by
    apply Bool.eq_iff_iff.mpr
    simp only [bne_iff_ne, Bool.not_eq_true', ne_eq]
    rw [attestationDataAt_eq_iff_words, ← wordsEqual_eq_true_iff]
    cases wordsEqual m a.data1 a.data2 <;> simp
  have hteq : ((attestationDataAt m a.data1).target.epoch ==
      (attestationDataAt m a.data2).target.epoch) =
      decide (u64At m (a.data1 + ATTESTATION_DATA_TARGET_EPOCH_OFFSET) =
              u64At m (a.data2 + ATTESTATION_DATA_TARGET_EPOCH_OFFSET)) := by
    apply Bool.eq_iff_iff.mpr
    simp only [attestationDataAt, checkpointAt, beq_iff_eq, decide_eq_true_eq]
    exact u64At_ofNat_eq_iff m
      (a.data1 + ATTESTATION_DATA_TARGET_EPOCH_OFFSET)
      (a.data2 + ATTESTATION_DATA_TARGET_EPOCH_OFFSET)
  have hslt : decide ((attestationDataAt m a.data1).source.epoch <
      (attestationDataAt m a.data2).source.epoch) =
      decide (u64At m (a.data1 + ATTESTATION_DATA_SOURCE_EPOCH_OFFSET) <
              u64At m (a.data2 + ATTESTATION_DATA_SOURCE_EPOCH_OFFSET)) := by
    simp only [attestationDataAt, checkpointAt, UInt64.lt_iff_toNat_lt,
      UInt64.toNat_ofNat_of_lt' hs1, UInt64.toNat_ofNat_of_lt' hs2]
  have htlt : decide ((attestationDataAt m a.data2).target.epoch <
      (attestationDataAt m a.data1).target.epoch) =
      decide (u64At m (a.data2 + ATTESTATION_DATA_TARGET_EPOCH_OFFSET) <
              u64At m (a.data1 + ATTESTATION_DATA_TARGET_EPOCH_OFFSET)) := by
    simp only [attestationDataAt, checkpointAt, UInt64.lt_iff_toNat_lt,
      UInt64.toNat_ofNat_of_lt' ht2, UInt64.toNat_ofNat_of_lt' ht1]
  rw [hne, hteq, hslt, htlt]

/-- Caller must:
- `data1`, `data2`, `out` are 8-byte aligned and fit in 64-bit address space
  (`128`, `128`, and `8` bytes respectively).
- Writable `out` is disjoint from `data1` and `data2`. -/
def entry (_ : Memory) (a : Args) : Prop :=
  a.data1 % 8 = 0 ∧ a.data2 % 8 = 0 ∧ a.out % 8 = 0 ∧
  Fits a.data1 ATTESTATION_DATA_BYTES ∧ Fits a.data2 ATTESTATION_DATA_BYTES ∧ Fits a.out 8 ∧
  Apart a.data1 ATTESTATION_DATA_BYTES a.out 8 ∧
  Apart a.data2 ATTESTATION_DATA_BYTES a.out 8

/-- Declared readable footprint: `data1[0..128)` and `data2[0..128)`. -/
def readable (_ : Memory) (a : Args) (p : Address) : Prop :=
  Within a.data1 ATTESTATION_DATA_BYTES p ∨ Within a.data2 ATTESTATION_DATA_BYTES p

/-- Declared writable footprint: `out[0..8)`. -/
def writable (_ : Memory) (a : Args) (p : Address) : Prop :=
  Within a.out 8 p

/-- Reference behaviour: returns `LANTERN_OK` (`0`) and stores `1` or `0` as u64 at `out`. -/
def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧
  HoldsU64 m' a.out (if ref m a then 1 else 0)

/-- Documented stack bound per ISA (`docs/reference/block-processing.md`). -/
def stackBound (isa : Isa) (_ : Memory) (_ : Args) : Nat :=
  match isa with
  | .x86_64 => 8
  | .arm64 => 0
  | .riscv64 => 0

/-- ISA-independent contract for `lantern_is_slashable_attestation_data` (`ARCHITECTURE.md` section 8). -/
def spec : Spec Args where
  name := "lantern_is_slashable_attestation_data"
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
  intro m a s m' _ _ hres
  rw [hres.1]
  decide

end Lantern.Reference.IsSlashableAttestationData
