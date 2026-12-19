import LanternProofs.JustificationSpans
import LanternProofs.ARM64.WeighJustificationAndFinalization.CpuLemmas

namespace Lantern.Proofs.ARM64.WeighJustificationAndFinalization

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.WeighJustificationAndFinalization
open Lantern.Proofs.WeighJustificationAndFinalization
open Lantern.Proofs.ARM64.lantern_get_total_active_balance (mkEvent)
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep conditionLo subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3800000
set_option maxRecDepth 16000

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p k n : Nat}

open Lantern.ARM64.ForkDataRoot (Stable platform store)
open Lantern.Reference.ForkDataRoot (Wrote)
open Lantern.ARM64



open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {src : Nat}

def finalLog (e : Env) (_a : Args) : List Event := [
    ev e 98,
    ev e 99]


theorem runFinal (ha : admitted e m a) (he : Entry m a)
    (h : Ready e 98 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (source a))
    (g2 : get s 2 = addr (pick a))
    (g4 : get s 4 = addr (a.out))
    (_g5 : get s 5 = addr (current a))
    (g6 : get s 6 = addr (bits a))
    (g7 : get s 7 = addr (header a)) :
    ∃ t, Ready e (if source a = 0 then 110 else 100) t ∧
      Segment e s t (finalLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 1 = addr (source a) ∧
      get t 2 = addr (pick a) ∧
      get t 4 = addr (a.out) ∧
      get t 6 = addr (bits a) ∧
      get t 7 = addr (header a) := by
  let s98 := s
  have h98 : Ready e 98 s98 := h
  have b98 : s98.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s99,h99,p98,flags98,m98,r98⟩ := compareImm ha h98 (by decide) 1 0x0 rfl
  have b99 : s99.mem.read8 = s.mem.read8 := by rw [m98]
  obtain ⟨s100,h100,p99,m99,r99⟩ := branch ha h99 (by decide) (j:=110) .EQ 44
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (source a = 0)
    (by rw [flags98,g1];simp only [ConditionHolds,subZ];exact wordEq (srcSmall he) (show 0 < 2^64 by decide))
  have b100 : s100.mem.read8 = s.mem.read8 := by rw [m99];exact b99
  exact ⟨_,
    h100,
    (p98.join p99),
    b100,
    (by rw [r99 0, r98 0, g0]),
    (by rw [r99 1, r98 1, g1]),
    (by rw [r99 2, r98 2, g2]),
    (by rw [r99 4, r98 4, g4]),
    (by rw [r99 6, r98 6, g6]),
    (by rw [r99 7, r98 7, g7])⟩

end Lantern.Proofs.ARM64.WeighJustificationAndFinalization
