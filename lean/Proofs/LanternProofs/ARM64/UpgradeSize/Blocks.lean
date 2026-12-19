import LanternProofs.ARM64.UpgradeSize.Builder
import LanternProofs.ARM64.UpgradeSize.Ordinary
import LanternProofs.ARM64.UpgradeSize.Waiting
import LanternProofs.ARM64.UpgradeSize.Standard
import LanternProofs.ARM64.UpgradeSize.Below
import LanternProofs.ARM64.UpgradeSize.Excess
import LanternProofs.ARM64.UpgradeSize.AdvanceScan
import LanternProofs.ARM64.UpgradeSize.Last
import LanternProofs.ARM64.UpgradeSize.Report
import LanternProofs.ARM64.UpgradeSize.Charge

namespace Lantern.ARM64.UpgradeSize

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.UpgradeSize
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 16000000
set_option maxRecDepth 16000

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p h pos n x y : Nat} {z : Part} {rs : List Part}

private theorem memPC (s : State) (v : BitVec 64) : (s.setPC v).mem = s.mem := rfl

theorem examine (ha : admitted e m a) (he : Entry m a) {s i n pos}
    (total : i+(n+1) = a.count) (hs : (backend e m a).scan pos i (n+1) s) :
    ∃ t, inspected e m a pos i (n+1) t ∧ (backend e m a).segment s t (checks .arm64 a i) := by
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
      (backend e m a).segment s t (checks .arm64 a i ++ bump .arm64 a i) := by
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
    Steps m a .arm64 (backend e m a) :=
  ⟨blockInit ha he, blockLoad ha he, blockQuery ha he, blockMultiply ha he,
    blockMinimum ha he, blockAdd ha he, blockTurn ha he, blockSelectList ha he,
    blockBeginScan ha he, blockMore ha he, blockAdvanceScan ha he, blockLast ha he,
    blockReport ha he, blockError ha he⟩

end Lantern.ARM64.UpgradeSize
