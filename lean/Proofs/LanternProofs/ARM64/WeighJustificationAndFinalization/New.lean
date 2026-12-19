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

def newLog (e : Env) (_a : Args) : List Event := [
    ev e 121,
    ev e 122]


theorem runNew (ha : admitted e m a) (_he : Entry m a)
    (h : Ready e 121 s)
    (g0 : get s 0 = addr (a.state))
    (g2 : get s 2 = addr (pick a))
    (g4 : get s 4 = addr (a.out))
    (g7 : get s 7 = addr (header a)) :
    ∃ t, Ready e (if pick a = 0 then 137 else 123) t ∧
      Segment e s t (newLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 2 = addr (pick a) ∧
      get t 4 = addr (a.out) ∧
      get t 7 = addr (header a) := by
  let s121 := s
  have h121 : Ready e 121 s121 := h
  have b121 : s121.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s122,h122,p121,flags121,m121,r121⟩ := compareImm ha h121 (by decide) 2 0x0 rfl
  have b122 : s122.mem.read8 = s.mem.read8 := by rw [m121]
  obtain ⟨s123,h123,p122,m122,r122⟩ := branch ha h122 (by decide) (j:=137) .EQ 60
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (pick a = 0)
    (by rw [flags121,g2];simp only [ConditionHolds,subZ];exact wordEq (pickLt a) (show 0 < 2^64 by decide))
  have b123 : s123.mem.read8 = s.mem.read8 := by rw [m122];exact b122
  exact ⟨_,
    h123,
    (p121.join p122),
    b123,
    (by rw [r122 0, r121 0, g0]),
    (by rw [r122 2, r121 2, g2]),
    (by rw [r122 4, r121 4, g4]),
    (by rw [r122 7, r121 7, g7])⟩

end Lantern.Proofs.ARM64.WeighJustificationAndFinalization
