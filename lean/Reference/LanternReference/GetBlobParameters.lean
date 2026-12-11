import EthLib.Consensus.ForkSchedule
import LanternReference.Common

/-!
EthLib-backed reference and ISA-independent `Lantern.Contract.Spec` for
`lantern_get_blob_parameters` (`docs/reference/block-processing.md`, `Role: L1`,
`ARCHITECTURE.md` sections 3, 6, 8).

Across `fulu` and `gloas` forks and both presets (`mainnet`, `minimal`), returns
the `BlobParameters` (`epoch`, `max_blobs_per_block`) of the last `BLOB_SCHEDULE`
entry in `config` whose epoch is at most `epoch`, or `(ELECTRA_FORK_EPOCH,
MAX_BLOBS_PER_BLOCK_ELECTRA)` if no such entry exists, using
`EthLib.Consensus.Config.getBlobParameters`. Writes the 16-byte `BlobParameters`
to `out` and returns `Status.OK` (`0`) always.
-/
namespace Lantern.Reference.GetBlobParameters

open Lantern.Reference
open Lantern.Contract
open Lantern.Models

/-- Total byte size of `Config` (`CONFIG_SIZE` in `include/lantern.inc`). -/
def configSize : Nat := 1928

/-- Byte offsets within `Config` (`include/lantern.inc`). -/
def electraForkEpochOffset : Nat := 80
def maxBlobsPerBlockElectraOffset : Nat := 208
def blobScheduleCountOffset : Nat := 400
def blobScheduleOffset : Nat := 408
def blobScheduleMax : Nat := 32

/-- ABI arguments for `lantern_get_blob_parameters(epoch, config, out)`. -/
structure Args where
  epoch : Nat
  config : Nat
  out : Nat
  deriving DecidableEq, Repr

/-- ABI pointer arguments in signature order. -/
def argsList (a : Args) : List Nat := [a.epoch, a.config, a.out]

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

/-- Number of `BLOB_SCHEDULE` entries in `Config` at `cfg`. -/
def blobScheduleCount (m : Memory) (cfg : Nat) : Nat :=
  u64At m (cfg + blobScheduleCountOffset)

/-- `i`-th `BLOB_SCHEDULE` entry's `EPOCH`. -/
def blobEntryEpoch (m : Memory) (cfg i : Nat) : Nat :=
  u64At m (cfg + blobScheduleOffset + 16 * i)

/-- `i`-th `BLOB_SCHEDULE` entry's `MAX_BLOBS_PER_BLOCK`. -/
def blobEntryLimit (m : Memory) (cfg i : Nat) : Nat :=
  u64At m (cfg + blobScheduleOffset + 16 * i + 8)

/-- Read `BLOB_SCHEDULE` entries from memory at `cfg` as `EthLib.Consensus.BlobScheduleEntry` list. -/
def blobScheduleList (m : Memory) (cfg : Nat) : List EthLib.Consensus.BlobScheduleEntry :=
  (List.range (blobScheduleCount m cfg)).map fun i =>
    ⟨UInt64.ofNat (blobEntryEpoch m cfg i), UInt64.ofNat (blobEntryLimit m cfg i)⟩

/-- Construct an `EthLib.Consensus.Config` carrying `ELECTRA_FORK_EPOCH`,
`MAX_BLOBS_PER_BLOCK_ELECTRA`, and `BLOB_SCHEDULE` from memory at `cfg`. -/
@[irreducible] def configAt (m : Memory) (cfg : Nat) : EthLib.Consensus.Config :=
  { EthLib.Consensus.Config.mainnet with
    ELECTRA_FORK_EPOCH := UInt64.ofNat (u64At m (cfg + electraForkEpochOffset))
    MAX_BLOBS_PER_BLOCK_ELECTRA := UInt64.ofNat (u64At m (cfg + maxBlobsPerBlockElectraOffset))
    BLOB_SCHEDULE := blobScheduleList m cfg }

private theorem configAt_electraEpoch (m : Memory) (cfg : Nat) :
    (configAt m cfg).ELECTRA_FORK_EPOCH = UInt64.ofNat (u64At m (cfg + electraForkEpochOffset)) := by
  unfold configAt; rfl

private theorem configAt_electraLimit (m : Memory) (cfg : Nat) :
    (configAt m cfg).MAX_BLOBS_PER_BLOCK_ELECTRA =
      UInt64.ofNat (u64At m (cfg + maxBlobsPerBlockElectraOffset)) := by
  unfold configAt; rfl

private theorem configAt_schedule (m : Memory) (cfg : Nat) :
    (configAt m cfg).BLOB_SCHEDULE = blobScheduleList m cfg := by
  unfold configAt; rfl

/-- EthLib reference function `EthLib.Consensus.Config.getBlobParameters`. -/
def ref (m : Memory) (a : Args) : EthLib.Consensus.BlobParameters :=
  (configAt m a.config).getBlobParameters (UInt64.ofNat (u64At m a.epoch))

/-- Backward scan of `BLOB_SCHEDULE` entries `0..k-1`, matching the assembly loop. -/
def scanSchedule (m : Memory) (cfg ep : Nat) : Nat → Nat × Nat
  | 0 => (u64At m (cfg + electraForkEpochOffset), u64At m (cfg + maxBlobsPerBlockElectraOffset))
  | k + 1 =>
    if blobEntryEpoch m cfg k ≤ ep then
      (blobEntryEpoch m cfg k, blobEntryLimit m cfg k)
    else
      scanSchedule m cfg ep k

private theorem uint64_ofNat_le_iff {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (UInt64.ofNat x ≤ UInt64.ofNat y) ↔ x ≤ y := by
  change (BitVec.ofNat 64 x).toNat ≤ (BitVec.ofNat 64 y).toNat ↔ x ≤ y
  simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]

private theorem uint64_ofNat_toNat {x : Nat} (hx : x < 2 ^ 64) :
    (UInt64.ofNat x).toNat = x := by
  change (BitVec.ofNat 64 x).toNat = x
  simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]

private theorem find?_pairwise_max {α : Type} {R : α → α → Prop} {p : α → Bool} :
    ∀ {l : List α} {y : α}, l.Pairwise R → l.find? p = some y →
      y ∈ l ∧ p y = true ∧ ∀ z ∈ l, p z = true → R y z ∨ z = y
  | [], _, _, h => by simp at h
  | a :: t, y, hpw, h => by
    rw [List.pairwise_cons] at hpw
    simp only [List.find?] at h
    by_cases ha : p a = true
    · simp only [ha] at h
      have hy : a = y := Option.some.inj h
      subst hy
      refine ⟨List.mem_cons_self, ha, fun z hz _ => ?_⟩
      rcases List.mem_cons.mp hz with rfl | hzt
      · exact Or.inr rfl
      · exact Or.inl (hpw.1 z hzt)
    · have ha' : p a = false := Bool.eq_false_iff.mpr ha
      simp only [ha'] at h
      obtain ⟨hy_mem, hy_p, hy_max⟩ := find?_pairwise_max hpw.2 h
      refine ⟨List.mem_cons_of_mem _ hy_mem, hy_p, fun z hz hzp => ?_⟩
      rcases List.mem_cons.mp hz with rfl | hzt
      · exact absurd hzp (by simp [ha'])
      · exact hy_max z hzt hzp

private theorem scanSchedule_none_of_all_gt (m : Memory) (cfg ep : Nat) :
    ∀ k, (∀ i, i < k → ep < blobEntryEpoch m cfg i) →
      scanSchedule m cfg ep k =
        (u64At m (cfg + electraForkEpochOffset), u64At m (cfg + maxBlobsPerBlockElectraOffset))
  | 0, _ => rfl
  | k + 1, h => by
    unfold scanSchedule
    have hgt : ¬ (blobEntryEpoch m cfg k ≤ ep) := Nat.not_le_of_gt (h k (Nat.lt_succ_self k))
    simp only [hgt, ↓reduceIte]
    exact scanSchedule_none_of_all_gt m cfg ep k fun i hi => h i (Nat.lt_succ_of_lt hi)

private theorem scanSchedule_some_of_max (m : Memory) (cfg ep : Nat)
    (hasc : ∀ i j, i < j → j < blobScheduleCount m cfg →
      blobEntryEpoch m cfg i < blobEntryEpoch m cfg j) :
    ∀ k, k ≤ blobScheduleCount m cfg →
      ∀ idx, idx < k → blobEntryEpoch m cfg idx ≤ ep →
        (∀ j, j < k → blobEntryEpoch m cfg j ≤ ep → blobEntryEpoch m cfg j ≤ blobEntryEpoch m cfg idx) →
        scanSchedule m cfg ep k = (blobEntryEpoch m cfg idx, blobEntryLimit m cfg idx)
  | 0, _, idx, hidx, _, _ => by omega
  | k + 1, hk, idx, hidx, hle, hmax => by
    unfold scanSchedule
    by_cases hlast : blobEntryEpoch m cfg k ≤ ep
    · simp only [hlast, ↓reduceIte]
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hidx) with hlt | rfl
      · have hstrict := hasc idx k hlt hk
        have hle2 := hmax k (Nat.lt_succ_self k) hlast
        omega
      · rfl
    · simp only [hlast, ↓reduceIte]
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hidx) with hlt | rfl
      · exact scanSchedule_some_of_max m cfg ep hasc k (by omega) idx hlt hle
          fun j hj hjl => hmax j (Nat.lt_succ_of_lt hj) hjl
      · exact absurd hle hlast

/-- Under the `Config` ascending-`EPOCH` rule (`docs/reference/helpers.md`),
`EthLib.Consensus.Config.getBlobParameters` equals the backward schedule scan
`(scanSchedule m a.config (u64At m a.epoch) (blobScheduleCount m a.config))`. -/
theorem ref_eq_scanSchedule (m : Memory) (a : Args)
    (hasc : ∀ i j, i < j → j < blobScheduleCount m a.config →
      blobEntryEpoch m a.config i < blobEntryEpoch m a.config j) :
    let sc := scanSchedule m a.config (u64At m a.epoch) (blobScheduleCount m a.config)
    (ref m a).epoch.toNat = sc.1 ∧ (ref m a).maxBlobsPerBlock.toNat = sc.2 := by
  let ep := u64At m a.epoch
  let n := blobScheduleCount m a.config
  let entries := blobScheduleList m a.config
  let le : EthLib.Consensus.BlobScheduleEntry → EthLib.Consensus.BlobScheduleEntry → Bool :=
    fun x y => decide (y.EPOCH ≤ x.EPOCH)
  let sorted := entries.mergeSort le
  have hperm : sorted.Perm entries := List.mergeSort_perm entries le
  have hpw : sorted.Pairwise (fun x y => le x y = true) := by
    apply List.pairwise_mergeSort
    · intro x y z hxy hyz
      simp only [le, decide_eq_true_eq] at hxy hyz ⊢
      exact Nat.le_trans hyz hxy
    · intro x y
      simp only [le, decide_eq_true_eq, Bool.or_eq_true]
      exact Nat.le_total (EthLib.Consensus.BlobScheduleEntry.EPOCH y).toNat
        (EthLib.Consensus.BlobScheduleEntry.EPOCH x).toNat
  have hep_lt : ep < 2 ^ 64 := u64At_lt m a.epoch
  have hpred_iff : ∀ i, i < n →
      ((UInt64.ofNat (blobEntryEpoch m a.config i) ≤ UInt64.ofNat ep) ↔
        blobEntryEpoch m a.config i ≤ ep) := fun i _ =>
    uint64_ofNat_le_iff (u64At_lt m _) hep_lt
  unfold ref EthLib.Consensus.Config.getBlobParameters EthLib.Consensus.latestStarted
  rw [configAt_schedule, configAt_electraEpoch, configAt_electraLimit]
  change (match sorted.find? (fun (x : EthLib.Consensus.BlobScheduleEntry) =>
      decide (x.EPOCH ≤ UInt64.ofNat ep)) with
    | some entry => (⟨entry.EPOCH, entry.MAX_BLOBS_PER_BLOCK⟩ : EthLib.Consensus.BlobParameters)
    | none => ⟨UInt64.ofNat (u64At m (a.config + electraForkEpochOffset)),
               UInt64.ofNat (u64At m (a.config + maxBlobsPerBlockElectraOffset))⟩).epoch.toNat =
      (scanSchedule m a.config ep n).1 ∧
    (match sorted.find? (fun (x : EthLib.Consensus.BlobScheduleEntry) =>
      decide (x.EPOCH ≤ UInt64.ofNat ep)) with
    | some entry => (⟨entry.EPOCH, entry.MAX_BLOBS_PER_BLOCK⟩ : EthLib.Consensus.BlobParameters)
    | none => ⟨UInt64.ofNat (u64At m (a.config + electraForkEpochOffset)),
               UInt64.ofNat (u64At m (a.config + maxBlobsPerBlockElectraOffset))⟩).maxBlobsPerBlock.toNat =
      (scanSchedule m a.config ep n).2
  cases hfind : sorted.find? (fun (x : EthLib.Consensus.BlobScheduleEntry) =>
      decide (x.EPOCH ≤ UInt64.ofNat ep)) with
  | none =>
    have hnone := List.find?_eq_none.mp hfind
    have hall : ∀ i, i < n → ep < blobEntryEpoch m a.config i := by
      intro i hi
      have hmem : (⟨UInt64.ofNat (blobEntryEpoch m a.config i),
          UInt64.ofNat (blobEntryLimit m a.config i)⟩ : EthLib.Consensus.BlobScheduleEntry) ∈ sorted := by
        rw [hperm.mem_iff]
        exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
      have hff := hnone _ hmem
      simp only [decide_eq_true_eq] at hff
      rw [hpred_iff i hi] at hff
      omega
    rw [scanSchedule_none_of_all_gt m a.config ep n hall]
    exact ⟨uint64_ofNat_toNat (u64At_lt m _), uint64_ofNat_toNat (u64At_lt m _)⟩
  | some y =>
    obtain ⟨hy_sorted, hy_pred, hy_max_sorted⟩ := find?_pairwise_max hpw hfind
    have hy_entries : y ∈ entries := hperm.mem_iff.mp hy_sorted
    obtain ⟨idx, hidx_range, hidx_eq⟩ := List.mem_map.mp hy_entries
    rw [List.mem_range] at hidx_range
    have hy_ep : blobEntryEpoch m a.config idx ≤ ep := by
      simp only [decide_eq_true_eq] at hy_pred
      rw [← hidx_eq] at hy_pred
      exact (hpred_iff idx hidx_range).mp hy_pred
    have hy_max : ∀ j, j < n → blobEntryEpoch m a.config j ≤ ep →
        blobEntryEpoch m a.config j ≤ blobEntryEpoch m a.config idx := by
      intro j hj hjl
      let z : EthLib.Consensus.BlobScheduleEntry :=
        ⟨UInt64.ofNat (blobEntryEpoch m a.config j), UInt64.ofNat (blobEntryLimit m a.config j)⟩
      have hz_sorted : z ∈ sorted := by
        rw [hperm.mem_iff]
        exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩
      have hz_pred : decide (z.EPOCH ≤ UInt64.ofNat ep) = true := by
        simp only [z, decide_eq_true_eq]
        exact (hpred_iff j hj).mpr hjl
      rcases hy_max_sorted z hz_sorted hz_pred with hrel | hzeq
      · simp only [le, decide_eq_true_eq] at hrel
        rw [← hidx_eq] at hrel
        change (UInt64.ofNat (blobEntryEpoch m a.config j)) ≤ (UInt64.ofNat (blobEntryEpoch m a.config idx)) at hrel
        exact (uint64_ofNat_le_iff (u64At_lt m _) (u64At_lt m _)).mp hrel
      · have hzep : z.EPOCH.toNat = y.EPOCH.toNat := congrArg (·.EPOCH.toNat) hzeq
        rw [← hidx_eq] at hzep
        dsimp only [z, blobEntryEpoch] at hzep
        rw [uint64_ofNat_toNat (u64At_lt m _), uint64_ofNat_toNat (u64At_lt m _)] at hzep
        exact Nat.le_of_eq hzep
    rw [scanSchedule_some_of_max m a.config ep hasc n (Nat.le_refl n) idx hidx_range hy_ep hy_max]
    rw [← hidx_eq]
    exact ⟨uint64_ofNat_toNat (u64At_lt m _), uint64_ofNat_toNat (u64At_lt m _)⟩

/-- Memory `[a, a + 16)` holds `BlobParameters` `bp`. -/
def HoldsBlobParameters (m : Memory) (a : Nat) (bp : EthLib.Consensus.BlobParameters) : Prop :=
  HoldsU64 m a bp.epoch.toNat ∧ HoldsU64 m (a + 8) bp.maxBlobsPerBlock.toNat

def entry (m : Memory) (a : Args) : Prop :=
  a.epoch % 8 = 0 ∧ Fits a.epoch 8 ∧
  a.config % 8 = 0 ∧ Fits a.config configSize ∧
  a.out % 8 = 0 ∧ Fits a.out 16 ∧
  Apart a.out 16 a.epoch 8 ∧
  Apart a.out 16 a.config configSize ∧
  blobScheduleCount m a.config ≤ blobScheduleMax ∧
  ∀ i j, i < j → j < blobScheduleCount m a.config →
    blobEntryEpoch m a.config i < blobEntryEpoch m a.config j

def readable (_ : Memory) (a : Args) (p : Address) : Prop :=
  Within a.epoch 8 p ∨ Within a.config configSize p

def writable (_ : Memory) (a : Args) (p : Address) : Prop :=
  Within a.out 16 p

def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧ HoldsBlobParameters m' a.out (ref m a)

theorem result_iff_scan {m : Memory} {a : Args} {status : Nat} {m' : Memory}
    (hasc : ∀ i j, i < j → j < blobScheduleCount m a.config →
      blobEntryEpoch m a.config i < blobEntryEpoch m a.config j) :
    result m a status m' ↔
      let sc := scanSchedule m a.config (u64At m a.epoch) (blobScheduleCount m a.config)
      status = Status.OK ∧ HoldsU64 m' a.out sc.1 ∧ HoldsU64 m' (a.out + 8) sc.2 := by
  have h := ref_eq_scanSchedule m a hasc
  unfold result HoldsBlobParameters
  simp only [h.1, h.2]

/-- Documented stack bound per ISA (`docs/reference/block-processing.md`). -/
def stackBytes : Isa → Nat
  | .x86_64 => 8
  | .arm64 => 0
  | .riscv64 => 0

/-- ISA-independent contract for `lantern_get_blob_parameters`. -/
def spec : Spec Args where
  name := "lantern_get_blob_parameters"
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
  rw [hres.1]
  decide

end Lantern.Reference.GetBlobParameters
