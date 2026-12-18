import LanternProofs.ShuffledPermutationHeaders
import LanternProofs.RISCV64.ShuffledPermutation.Local

noncomputable section
namespace Lantern.Proofs.RISCV64.ShuffledPermutation

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ShuffledPermutation
open Lantern.Reference.ShuffledIndex (rounds roundBound prefixIndex prefixBound seedAt Seed inside rootExt)
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.RISCV64.lantern_sha256_short (shaOffset CodeLoaded shaAddress)

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


open EthLib.Consensus.Shuffle
open Lantern.Reference.ShuffledIndex (candidate position positionBound)
variable {seed : Seed} {xs : List Event}
theorem quietSafe (ha : admitted e m a) (i : Nat) : Safe e a [quiet e i] := by
  apply localSafe ha
  · intro x hx
    obtain rfl := List.mem_singleton.mp hx
    change atSP e i = _ ∨ atSP e i = _
    unfold atSP;split <;> simp
  · change ∀ x ∈ ([] : List DataAccess), Permitted e a x
    simp
  · change ∀ c ∈ ([] : List String), c ∈ spec.callees
    simp


theorem emptySafe : Safe e a [] := ⟨by simp [dataBytes],by simp,by simp [calls]⟩

theorem initBounds (l : Layout m a n) (ha : admitted e m a) (le : k ≤ n) :
    Safe e a (identityLog e a k) ∧ (identityLog e a k).length ≤ 8*k := by
  induction k with
  | zero => exact ⟨emptySafe,le_rfl⟩
  | succ k ih =>
    obtain ⟨safe,len⟩ := ih (by omega)
    rw [identityLog,List.range_succ,List.flatMap_append,List.flatMap_singleton]
    refine ⟨safe.join (initSafe l.entry ha l (by omega)),?_⟩
    rw [List.length_append,show (initEvents e a k).length = 4 from rfl]
    unfold identityLog at len;omega

theorem swapBounds (l : Layout m a n) (ha : admitted e m a) (le : k ≤ n) :
    Safe e a (swapLog e a seed n j k) ∧ (swapLog e a seed n j k).length ≤ 40*k := by
  induction k with
  | zero => exact ⟨emptySafe,le_rfl⟩
  | succ k ih =>
    obtain ⟨safe,len⟩ := ih (by omega)
    have hk : k < n := by omega
    rw [swapLog,List.range_succ,List.flatMap_append,List.flatMap_singleton]
    have q := quietSafe ha
    have fe (x) : Safe e a (flipEvents e x n) := by
      unfold flipEvents;split
      · exact q _
      · exact (q _).join (q _)
    have big (x y) : Safe e a (largerEvents e x y) := by
      unfold largerEvents;split
      · exact (q 340).join (q 344)
      · exact ((q 340).join (q 344)).join (q 348)
    have pick (z) : Safe e a (pickEvents e z) := by
      unfold pickEvents;split
      · exact (q _).join (q _)
      · exact q _
    have hp := positionBound (p := pivot seed j n) (prefixBound seed hk j)
    have st : Safe e a (stepLog e a seed n j k) :=
      (((((firstSafe l.entry ha l hk).join (fe _)).join (big _ _)).join
        (byteSafe l.entry ha l hp)).join (pick _)).join (writeSafe l.entry ha l hk)
    refine ⟨safe.join st,?_⟩
    have f (x) : (flipEvents e x n).length ≤ 2 := by unfold flipEvents;split <;> simp
    have b (x y) : (largerEvents e x y).length ≤ 3 := by unfold largerEvents;split <;> simp
    have p (bit) : (pickEvents e bit).length ≤ 2 := by unfold pickEvents;split <;> simp
    have step : (stepLog e a seed n j k).length ≤ 40 := by
      let x := prefixIndex seed n k j
      let pv := pivot seed j n
      let pos := position x n pv
      have ff := f (pv+n-x)
      have bb := b x (candidate x n pv)
      have pp := p (bitAt (bucketBits seed j (pos/256)) pos)
      unfold pos pv x at pp
      unfold pv x at ff bb
      simp only [stepLog,chooseLog,List.length_append,show (firstLoad e a k).length = 3 from rfl,
        show (writeLog e a k).length = 4 from rfl,byteEvents,List.length_cons,List.length_nil]
      omega
    rw [List.length_append];unfold swapLog at len;omega

theorem HashRun.length {f : Final} (h : HashRun e a n p u s f l) :
    l.length ≤ 18 + 6*n + 2*(Crypto.RISCV64.callCode n).length := by
  have z : l.length ≤ Lantern.RISCV64.lantern_sha256_short.stepBound s.mem (hashArgs (low e) p) := h.result.steps
  unfold Lantern.RISCV64.lantern_sha256_short.stepBound at z
  rw [show (hashArgs (low e) p).byteCount s.mem = n from h.len] at z
  exact z


def bucketBound := 300 + 2*(Crypto.RISCV64.callCode 37).length
def iterationBound (n : Nat) := 300 + 2*(Crypto.RISCV64.callCode 33).length + bucketBound*buckets n + 40*n

theorem BucketLog.bounds (he : Entry m a) (ha : admitted e m a) (h : BucketLog e a k xs) :
    Safe e a xs ∧ xs.length ≤ bucketBound*k := by
  induction h with
  | nil => exact ⟨emptySafe,le_rfl⟩
  | @step k l ys u t f _ hash ih =>
    have q := quietSafe ha
    have st := (((q 260).join (q 264)).join (prepareSafe he ha 268)).join (q 284)
    have pre := ((q 256).join st).join (setupSafe he ha 288)
    refine ⟨ih.1.join ((pre.join (hash.safe (by decide) ha)).join ((q 304).join (q 308))),?_⟩
    have := hash.length
    have prev := ih.2
    rw [List.length_append,bucketEvents,List.length_append,List.length_append,
      show ([quiet e 256] ++ packEvents e ++ setupEvents e 288).length = 12 by rfl,
      show [quiet e 304,quiet e 308].length = 2 by rfl,Nat.mul_succ]
    unfold bucketBound at *;omega

theorem History.bounds (layout : Layout m a n) (ha : admitted e m a) (h : History e a seed n j xs) :
    Safe e a xs ∧ xs.length ≤ iterationBound n*j := by
  induction h with
  | start => exact ⟨emptySafe,le_rfl⟩
  | @step u w f l r ys j _ hash hist ih =>
    have he := layout.entry
    have q := quietSafe ha
    have pivot := (((prepareSafe he ha 212).join (setupSafe he ha 228)).join
      (hash.safe (by decide) ha)).join (reduceSafe he ha)
    obtain ⟨s1,b1⟩ := hist.bounds he ha
    obtain ⟨s2,b2⟩ := swapBounds (seed := seed) (j := j) layout ha (Nat.le_refl _)
    refine ⟨ih.1.join (((((((q 204).join (q 208)).join pivot).join s1).join
      (((q 256).join (q 312)).join (q 316))).join s2).join ((q 400).join (q 404))),?_⟩
    have := hash.length
    have prev := ih.2
    simp only [pass,pivotEvents,List.length_append,List.length_cons,List.length_nil,Nat.mul_succ,
      show (prepareEvents e 212).length = 4 by rfl,show (setupEvents e 228).length = 4 by rfl,
      show (reduceEvents e).length = 3 by rfl]
    unfold iterationBound at *;omega

end Lantern.Proofs.RISCV64.ShuffledPermutation
