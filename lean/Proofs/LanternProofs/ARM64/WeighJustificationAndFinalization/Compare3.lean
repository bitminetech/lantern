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

def compare3Log (e : Env) (_a : Args) : List Event := [
    ev e 94,
    ev e 95]


theorem runCompare3 (ha : admitted e m a) (_he : Entry m a)
    (ok : (a.words 6).toNat+1 < 2^64)
    (h : Ready e 94 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (src))
    (g2 : get s 2 = addr (pick a))
    (g3 : get s 3 = addr ((a.words 6).toNat+1))
    (g4 : get s 4 = addr (a.out))
    (g5 : get s 5 = addr (current a))
    (g6 : get s 6 = addr (bits a))
    (g7 : get s 7 = addr (header a)) :
    ∃ t, Ready e (if (a.words 6).toNat+1 ≠ current a then 98 else 96) t ∧
      Segment e s t (compare3Log e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 1 = addr (src) ∧
      get t 2 = addr (pick a) ∧
      get t 4 = addr (a.out) ∧
      get t 5 = addr (current a) ∧
      get t 6 = addr (bits a) ∧
      get t 7 = addr (header a) := by
  let s94 := s
  have h94 : Ready e 94 s94 := h
  have b94 : s94.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s95,h95,p94,flags94,m94,r94⟩ := compareStep ha h94 (by decide) 3 5 rfl
  have b95 : s95.mem.read8 = s.mem.read8 := by rw [m94]
  obtain ⟨s96,h96,p95,m95,r95⟩ := branch ha h95 (by decide) (j:=98) .NE 12
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl ((a.words 6).toNat+1 ≠ current a)
    (by rw [flags94,g3,g5];simp only [ConditionHolds,subZ];exact notEq ok (show current a < 2^64 by have := epochBound a;omega))
  have b96 : s96.mem.read8 = s.mem.read8 := by rw [m95];exact b95
  exact ⟨_,
    h96,
    (p94.join p95),
    b96,
    (by rw [r95 0, r94 0, g0]),
    (by rw [r95 1, r94 1, g1]),
    (by rw [r95 2, r94 2, g2]),
    (by rw [r95 4, r94 4, g4]),
    (by rw [r95 5, r94 5, g5]),
    (by rw [r95 6, r94 6, g6]),
    (by rw [r95 7, r94 7, g7])⟩

end Lantern.Proofs.ARM64.WeighJustificationAndFinalization
