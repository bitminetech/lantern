import LanternProofs.RISCV64.ShuffledIndex.Local

noncomputable section
namespace Lantern.Proofs.RISCV64.ShuffledIndex

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ShuffledIndex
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
variable {x : Nat} {l : List Event} {seed : Seed}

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

theorem middleSafe (he : Entry m a) (ha : admitted e m a) (x n p : Nat) : Safe e a (middle e x n p) := by
  have q := quietSafe ha
  have l : Safe e a (flipEvents e (p+n-x) n) := by
    unfold flipEvents;split
    · exact q _
    · exact (q _).join (q _)
  have r : Safe e a (largerEvents e x (candidate x n p)) := by
    unfold largerEvents;split
    · exact (q 180).join (q 184)
    · exact ((q 180).join (q 184)).join (q 188)
  exact (((reduceSafe he ha).join l).join r).join ((q 192).join (q 196))

theorem History.safe (he : Entry m a) (ha : admitted e m a) (h : History e a seed n x j l) :
    Safe e a l := by
  induction h with
  | start =>
    refine ⟨?_,?_,?_⟩ <;> simp [dataBytes,calls]
  | step prev first second ih =>
    have q := quietSafe ha
    have last (p : Nat) (bits : Seed) : Safe e a (finishRound e p bits) := by
      have pick : Safe e a (pickEvents e (bitAt bits p)) := by
        unfold pickEvents;split
        · exact (q 260).join (q 264)
        · exact q 260
      exact ((byteSafe he ha p).join pick).join ((q 268).join (q 272))
    apply ih.join
    unfold pass pivotEvents bucketEvents
    exact (((((q 116).join (q 120)).join ((prepareSafe he ha 124).join (first.safe (by decide) ha))).join
      (middleSafe he ha _ _ _)).join ((prepareSafe he ha 200).join (second.safe (by decide) ha))).join (last _ _)

theorem HashRun.length {f : Final} (h : HashRun e a n u s f l) :
    l.length ≤ 18 + 6*n + 2*(Crypto.RISCV64.callCode n).length := by
  have z : l.length ≤ Lantern.RISCV64.lantern_sha256_short.stepBound s.mem (hashArgs (low e)) := h.result.steps
  unfold Lantern.RISCV64.lantern_sha256_short.stepBound at z
  rw [show (hashArgs (low e)).byteCount s.mem = n from h.len] at z
  exact z

theorem History.length (h : History e a seed n x j l) :
    l.length ≤ (600 + 2*(Crypto.RISCV64.callCode 33).length + 2*(Crypto.RISCV64.callCode 37).length)*j := by
  induction h with
  | start => simp
  | @step u v s t f g l r tail j prev first second ih =>
    have l1 := first.length
    have l2 := second.length
    have mid (x n p) : (middle e x n p).length ≤ 12 := by
      unfold middle flipEvents largerEvents
      split <;> split <;> simp [reduceEvents]
    have fin (p bits) : (finishRound e p bits).length ≤ 11 := by
      unfold finishRound pickEvents
      split <;> simp [byteEvents]
    simp only [pass,pivotEvents,bucketEvents,List.length_append,List.length_cons,List.length_nil,Nat.mul_succ,
      show (prepareEvents e 124).length = 4 by rfl,show (setupEvents e 140).length = 4 by rfl,
      show (prepareEvents e 200).length = 4 by rfl,show (setupEvents e 216).length = 4 by rfl]
    let pos := position (prefixIndex seed n x j) n (pivot seed j n)
    have endBound := fin pos (bucketBits seed j (pos/256))
    unfold pos at endBound
    have midBound := mid (prefixIndex seed n x j) n (pivot seed j n)
    omega

end Lantern.Proofs.RISCV64.ShuffledIndex
