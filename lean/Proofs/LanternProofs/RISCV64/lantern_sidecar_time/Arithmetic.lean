import LanternProofs.RISCV64.lantern_sidecar_time.Program
import LanternProofs.SidecarTime.Arithmetic

noncomputable section
namespace Lantern.Proofs.RISCV64.lantern_sidecar_time

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.SidecarTime
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000
set_option maxHeartbeats 14000000

open Lantern.Proofs.SidecarTime
theorem carry {x y : Nat} (hx : x < 2^64) (hy : y < 2^64) :
    (addr (x+y)).toNat < (addr x).toNat ↔ 2^64 ≤ x+y := by
  rw [exactWord hx, BitVec.toNat_ofNat]
  omega

theorem zeroTest (x : BitVec 64) : 0 < x.toNat ↔ x ≠ 0 := by
  rw [Ne, BitVec.toNat_eq]
  change 0 < x.toNat ↔ ¬x.toNat = 0
  omega

theorem mask (x : Nat)  :
    addr x ||| ((0#64) - (if 2^64 ≤ x then 1 else 0)) = addr (sat x) := by
  rw [← capTest]
  split
  · change addr x ||| BitVec.allOnes 64 = _
    rw [BitVec.or_allOnes]
    rfl
  · simp

theorem pairZero {x y : Nat} (hx : x < 2^64) (hy : y < 2^64) (v : Addr) :
    addr (x*y/2^64) ||| v = 0 ↔ x*y < 2^64 ∧ v = 0 := by
  rw [← highZero hx hy]
  exact BitVec.or_eq_zero_iff

theorem productMask {x y z : Nat} (hx : x < 2^64) (hy : y < 2^64) (hz : z < 2^64) :
    addr (x*y+z) ||| ((0#64) - (if 0 < (addr (x*y/2^64) |||
      (if (addr (x*y+z)).toNat < (addr (x*y)).toNat then 1 else 0)).toNat then 1 else 0)) =
      addr (sat (x*y+z)) := by
  simp only [zeroTest, Ne, pairZero hx hy]
  by_cases h : x*y < 2^64
  · simp only [carry h hz]
    simp only [h, true_and]
    by_cases he : 2^64 ≤ x*y+z <;> simpa [he] using mask (x*y+z)
  · simp only [h, false_and, not_false_eq_true, ite_true]
    rw [← capTest, ite_eq_left (by omega)]
    change addr (x*y+z) ||| BitVec.allOnes 64 = _
    rw [BitVec.or_allOnes]
    rfl

theorem epochBit (m : Memory) (a : Args) :
    (if (addr (field m a 40 * field m a 48 / 2^64) |||
       (if (addr (field m a 40 * field m a 48)).toNat < (addr (field m a 0)).toNat then 1 else 0)).toNat < 1
       then 1 else 0 : Addr) = (if finalizedHit m a then 1 else 0) := by
  have h (x : Addr) : x.toNat < 1 ↔ x = 0 := by rw [BitVec.toNat_eq]; change _ ↔ x.toNat = 0; omega
  simp only [h, pairZero (fieldLt _ _ _) (fieldLt _ _ _), exactWord (fieldLt _ _ 0)]
  unfold finalizedHit
  by_cases hn : field m a 40 * field m a 48 < 2^64
  · rw [exactWord hn]
    by_cases hl : field m a 40 * field m a 48 < field m a 0
    · simp [hn,hl,Nat.not_le_of_lt hl]
    · simp [hn,hl,Nat.le_of_not_gt hl]
  · simp [hn]

end Lantern.Proofs.RISCV64.lantern_sidecar_time
