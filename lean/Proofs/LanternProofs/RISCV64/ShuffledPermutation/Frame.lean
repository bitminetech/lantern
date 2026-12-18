import LanternProofs.ShuffledPermutationHeaders
import LanternProofs.RISCV64.ShuffledPermutation.Admissible
import LanternProofs.RISCV64.ShuffledPermutation.Cycle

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

variable {x : Nat}
theorem seedEq (ha : admitted e m a) {b c : Reference.Memory}
    (same : ∀ q, Within (low e) 32 q → b q = c q) : seedAt b (low e) = seedAt c (low e) := by
  apply Vector.ext
  intro i hi
  simp only [seedAt,Vector.getElem_ofFn,byteAt]
  rw [same _ (inside (localFit ha (i := 0) (n := 32) (by decide)) hi)]


theorem Round.rebuild (ha : admitted e m a) (h : Round e m a u s i x j)
    (ht : Ready e a.preset k v t) (keep : Same s t)
    (orig : Frame e a m t.mem) (heads : Headers a t.mem x)
    (same : ∀ q, Within (low e) 32 q ∨ Within (low e+80) 88 q → t.mem q = s.mem q) :
    Round e m a v t k x j :=
  ⟨ht,⟨⟨⟨h.saved.keep ha (by decide) (fun q z => same q (.inr z)),orig,
    fun d hd => (keep d (.inl hd)).trans (h.held d hd),heads⟩,
    (keep _ (by decide)).trans h.count,(keep _ (by decide)).trans h.seed,
    (keep _ (by decide)).trans h.work,(keep _ (by decide)).trans h.out,(keep _ (by decide)).trans h.bc⟩,
    (keep _ (by decide)).trans h.number,(keep _ (by decide)).trans h.data,
    (seedEq ha (fun q z => same q (.inl z))).trans h.copied⟩⟩

theorem Round.carry (h : Round e m a u s i x j)
    (ht : Ready e a.preset k v t) (mem : t.mem = s.mem)
    (reg : ∀ d, Keep d → d ≠ 23 → d ≠ 26 → t.reg d = s.reg d) :
    Round e m a v t k x j := by
  refine ⟨ht,⟨⟨⟨mem.symm ▸ h.saved,mem.symm ▸ h.frame,?_,mem.symm ▸ h.heads⟩,?_,?_,?_,?_,?_⟩,?_,?_,mem.symm ▸ h.copied⟩⟩
  · intro d hd
    refine (reg d (.inl hd) ?_ ?_).trans (h.held d hd)
    all_goals rcases hd with rfl|rfl|rfl|rfl <;> decide
  · exact (reg _ (by decide) (by decide) (by decide)).trans h.count
  · exact (reg _ (by decide) (by decide) (by decide)).trans h.seed
  · exact (reg _ (by decide) (by decide) (by decide)).trans h.work
  · exact (reg _ (by decide) (by decide) (by decide)).trans h.out
  · exact (reg _ (by decide) (by decide) (by decide)).trans h.bc
  · exact (reg _ (by decide) (by decide) (by decide)).trans h.number
  · exact (reg _ (by decide) (by decide) (by decide)).trans h.data
def prepareEvents (e : Env) (i : Nat) :=
  [rwEvent e i true (low e+32) 8,quiet e (i+4),quiet e (i+8),rwEvent e (i+12) true (low e+72) 8]


end Lantern.Proofs.RISCV64.ShuffledPermutation
