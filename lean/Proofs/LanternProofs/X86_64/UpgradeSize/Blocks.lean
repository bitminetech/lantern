import LanternProofs.X86_64.UpgradeSize.Builder
import LanternProofs.X86_64.UpgradeSize.Ordinary
import LanternProofs.X86_64.UpgradeSize.Waiting
import LanternProofs.X86_64.UpgradeSize.Standard
import LanternProofs.X86_64.UpgradeSize.Below
import LanternProofs.X86_64.UpgradeSize.Excess
import LanternProofs.X86_64.UpgradeSize.AdvanceScan
import LanternProofs.X86_64.UpgradeSize.Last
import LanternProofs.X86_64.UpgradeSize.Report
import LanternProofs.X86_64.UpgradeSize.Charge
namespace Lantern.X86_64.UpgradeSize

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.UpgradeSize Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open Lantern.Proofs.X86_64.lantern_node_eth1_check
  (slot sp retAddr push pop subSp addSp moveSp pushState popState pushStep popStep subStep addStep
    savedWords frameMemory frameWord frameReturnWord stackHeight addrSlot writeOutside)

variable {e : Env} {m : Memory} {a : Args} {s b : Cpu} {i : Nat}

open Lantern.Proofs.X86_64.lantern_node_eth1_check
  (putRegSame putRegOther setRegSame setRegOther setSp put returned retStep retInst)

theorem examine (ha : admitted e m a) (he : Entry m a) {s i n pos}
    (total : i+(n+1) = a.count) (hs : (backend e m a).scan pos i (n+1) s) :
    ∃ t, inspected e m a pos i (n+1) t ∧ (backend e m a).segment s t (checks .x86_64 a i) := by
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
      (backend e m a).segment s t (checks .x86_64 a i ++ bump .x86_64 a i) := by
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
    Steps m a .x86_64 (backend e m a) :=
  ⟨blockInit ha he, blockLoad ha he, blockQuery ha he, blockMultiply ha he,
    blockMinimum ha he, blockAdd ha he, blockTurn ha he, blockSelectList ha he,
    blockBeginScan ha he, blockMore ha he, blockAdvanceScan ha he, blockLast ha he,
    blockReport ha he, blockError ha he⟩

end Lantern.X86_64.UpgradeSize
