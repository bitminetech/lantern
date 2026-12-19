import LanternProofs.RISCV64.UpgradeSize.Builder
import LanternProofs.RISCV64.UpgradeSize.Ordinary
import LanternProofs.RISCV64.UpgradeSize.Waiting
import LanternProofs.RISCV64.UpgradeSize.Standard
import LanternProofs.RISCV64.UpgradeSize.Below
import LanternProofs.RISCV64.UpgradeSize.Excess
import LanternProofs.RISCV64.UpgradeSize.AdvanceScan
import LanternProofs.RISCV64.UpgradeSize.Last
import LanternProofs.RISCV64.UpgradeSize.Report
import LanternProofs.RISCV64.UpgradeSize.Charge

noncomputable section
namespace Lantern.Proofs.RISCV64.UpgradeSize

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.UpgradeSize
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)

open lantern_store_size (accesses)

variable {e : Env} {s t : Final} {m : Lantern.Reference.Memory} {a : Args}

private theorem access0_of_mod2 {a : Addr} (h : a.toNat % 2 = 0) :
    Sail.BitVec.access a 0 = 0#1 := by
  have h0 : a[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]
    simp [h]
  simp [Sail.BitVec.access, h0]

theorem examine (ha : admitted e m a) (he : Entry m a) {s i n pos}
    (total : i+(n+1) = a.count) (hs : (backend e m a).scan pos i (n+1) s) :
    ∃ t, inspected e m a pos i (n+1) t ∧ (backend e m a).segment s t (checks .riscv64 a i) := by
  by_cases hz : a.other = 0
  · by_cases cr : (a.record i).credential = 176#8
    · exact inspectBuilder ha he total hz cr hs
    · exact inspectOrdinary ha he total hz cr hs
  by_cases ac : (a.record i).activation = 18446744073709551615
  · exact inspectWaiting ha he total hz ac hs
  by_cases cr : (a.record i).credential = 2#8
  · by_cases bal : (a.record i).balance ≤ a.threshold
    · exact inspectBelow ha he total hz ac cr bal hs
    · exact inspectExcess ha he total hz ac cr (Nat.lt_of_not_le bal) hs
  exact inspectStandard ha he total hz ac cr hs

theorem blockMore (ha : admitted e m a) (he : Entry m a) :
    ∀ {s i n pos}, i+(n+1) = a.count → pos < cap → (backend e m a).scan pos i (n+1) s →
    ∃ t, (if plus a i pos < cap then (backend e m a).advanceAt (plus a i pos) i (n+1) t else (backend e m a).failed t) ∧
      (backend e m a).segment s t (checks .riscv64 a i ++ bump .riscv64 a i) := by
  intro s i n pos total hp hs
  obtain ⟨u,hu,w⟩ := examine ha he total hs
  unfold inspected at hu
  by_cases ok : a.queued i = true
  · rw [ite_eq_left ok] at hu
    obtain ⟨t,ht,seg⟩ := addQueued ha hp hu
    simp only [plus,bump,ite_eq_left ok]
    exact ⟨t,ht,(backend e m a).chain w seg⟩
  · rw [ite_eq_right ok] at hu
    simp only [plus,bump,ite_eq_right ok,ite_eq_left hp,List.append_nil]
    exact ⟨u,hu,w⟩

theorem blocks (ha : admitted e m a) (he : Entry m a) :
    Steps m a .riscv64 (backend e m a) :=
  ⟨blockInit ha he, blockLoad ha he, blockQuery ha he, blockMultiply ha he,
    blockMinimum ha he, blockAdd ha he, blockTurn ha he, blockSelectList ha he,
    blockBeginScan ha he, blockMore ha he, blockAdvanceScan ha he, blockLast ha he,
    blockReport ha he, blockError ha he⟩

end Lantern.Proofs.RISCV64.UpgradeSize
