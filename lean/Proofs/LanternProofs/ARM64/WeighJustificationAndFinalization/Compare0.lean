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

def compare0Log (e : Env) (_a : Args) : List Event := [
    ev e 61,
    ev e 62]


theorem runCompare0 (ha : admitted e m a) (_he : Entry m a)
    (ok : (a.words 1).toNat+3 < 2^64)
    (h : Ready e 61 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (src))
    (g2 : get s 2 = addr (pick a))
    (g3 : get s 3 = addr ((a.words 1).toNat+3))
    (g4 : get s 4 = addr (a.out))
    (g5 : get s 5 = addr (current a))
    (g6 : get s 6 = addr (bits a))
    (g7 : get s 7 = addr (header a)) :
    ∃ t, Ready e (if (a.words 1).toNat+3 ≠ current a then 65 else 63) t ∧
      Segment e s t (compare0Log e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 1 = addr (src) ∧
      get t 2 = addr (pick a) ∧
      get t 4 = addr (a.out) ∧
      get t 5 = addr (current a) ∧
      get t 6 = addr (bits a) ∧
      get t 7 = addr (header a) := by
  let s61 := s
  have h61 : Ready e 61 s61 := h
  have b61 : s61.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s62,h62,p61,flags61,m61,r61⟩ := compareStep ha h61 (by decide) 3 5 rfl
  have b62 : s62.mem.read8 = s.mem.read8 := by rw [m61]
  obtain ⟨s63,h63,p62,m62,r62⟩ := branch ha h62 (by decide) (j:=65) .NE 12
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl ((a.words 1).toNat+3 ≠ current a)
    (by rw [flags61,g3,g5];simp only [ConditionHolds,subZ];exact notEq ok (show current a < 2^64 by have := epochBound a;omega))
  have b63 : s63.mem.read8 = s.mem.read8 := by rw [m62];exact b62
  exact ⟨_,
    h63,
    (p61.join p62),
    b63,
    (by rw [r62 0, r61 0, g0]),
    (by rw [r62 1, r61 1, g1]),
    (by rw [r62 2, r61 2, g2]),
    (by rw [r62 4, r61 4, g4]),
    (by rw [r62 5, r61 5, g5]),
    (by rw [r62 6, r61 6, g6]),
    (by rw [r62 7, r61 7, g7])⟩

end Lantern.Proofs.ARM64.WeighJustificationAndFinalization
