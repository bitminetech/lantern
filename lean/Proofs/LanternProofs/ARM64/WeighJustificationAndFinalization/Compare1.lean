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

def compare1Log (e : Env) (_a : Args) : List Event := [
    ev e 72,
    ev e 73]


theorem runCompare1 (ha : admitted e m a) (_he : Entry m a)
    (ok : (a.words 1).toNat+2 < 2^64)
    (h : Ready e 72 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (src))
    (g2 : get s 2 = addr (pick a))
    (g3 : get s 3 = addr ((a.words 1).toNat+2))
    (g4 : get s 4 = addr (a.out))
    (g5 : get s 5 = addr (current a))
    (g6 : get s 6 = addr (bits a))
    (g7 : get s 7 = addr (header a)) :
    ∃ t, Ready e (if (a.words 1).toNat+2 ≠ current a then 76 else 74) t ∧
      Segment e s t (compare1Log e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 1 = addr (src) ∧
      get t 2 = addr (pick a) ∧
      get t 4 = addr (a.out) ∧
      get t 5 = addr (current a) ∧
      get t 6 = addr (bits a) ∧
      get t 7 = addr (header a) := by
  let s72 := s
  have h72 : Ready e 72 s72 := h
  have b72 : s72.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s73,h73,p72,flags72,m72,r72⟩ := compareStep ha h72 (by decide) 3 5 rfl
  have b73 : s73.mem.read8 = s.mem.read8 := by rw [m72]
  obtain ⟨s74,h74,p73,m73,r73⟩ := branch ha h73 (by decide) (j:=76) .NE 12
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl ((a.words 1).toNat+2 ≠ current a)
    (by rw [flags72,g3,g5];simp only [ConditionHolds,subZ];exact notEq ok (show current a < 2^64 by have := epochBound a;omega))
  have b74 : s74.mem.read8 = s.mem.read8 := by rw [m73];exact b73
  exact ⟨_,
    h74,
    (p72.join p73),
    b74,
    (by rw [r73 0, r72 0, g0]),
    (by rw [r73 1, r72 1, g1]),
    (by rw [r73 2, r72 2, g2]),
    (by rw [r73 4, r72 4, g4]),
    (by rw [r73 5, r72 5, g5]),
    (by rw [r73 6, r72 6, g6]),
    (by rw [r73 7, r72 7, g7])⟩

end Lantern.Proofs.ARM64.WeighJustificationAndFinalization
