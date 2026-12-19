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

def compare2Log (e : Env) (_a : Args) : List Event := [
    ev e 83,
    ev e 84]


theorem runCompare2 (ha : admitted e m a) (_he : Entry m a)
    (ok : (a.words 6).toNat+2 < 2^64)
    (h : Ready e 83 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (src))
    (g2 : get s 2 = addr (pick a))
    (g3 : get s 3 = addr ((a.words 6).toNat+2))
    (g4 : get s 4 = addr (a.out))
    (g5 : get s 5 = addr (current a))
    (g6 : get s 6 = addr (bits a))
    (g7 : get s 7 = addr (header a)) :
    ∃ t, Ready e (if (a.words 6).toNat+2 ≠ current a then 87 else 85) t ∧
      Segment e s t (compare2Log e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 1 = addr (src) ∧
      get t 2 = addr (pick a) ∧
      get t 4 = addr (a.out) ∧
      get t 5 = addr (current a) ∧
      get t 6 = addr (bits a) ∧
      get t 7 = addr (header a) := by
  let s83 := s
  have h83 : Ready e 83 s83 := h
  have b83 : s83.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s84,h84,p83,flags83,m83,r83⟩ := compareStep ha h83 (by decide) 3 5 rfl
  have b84 : s84.mem.read8 = s.mem.read8 := by rw [m83]
  obtain ⟨s85,h85,p84,m84,r84⟩ := branch ha h84 (by decide) (j:=87) .NE 12
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl ((a.words 6).toNat+2 ≠ current a)
    (by rw [flags83,g3,g5];simp only [ConditionHolds,subZ];exact notEq ok (show current a < 2^64 by have := epochBound a;omega))
  have b85 : s85.mem.read8 = s.mem.read8 := by rw [m84];exact b84
  exact ⟨_,
    h85,
    (p83.join p84),
    b85,
    (by rw [r84 0, r83 0, g0]),
    (by rw [r84 1, r83 1, g1]),
    (by rw [r84 2, r83 2, g2]),
    (by rw [r84 4, r83 4, g4]),
    (by rw [r84 5, r83 5, g5]),
    (by rw [r84 6, r83 6, g6]),
    (by rw [r84 7, r83 7, g7])⟩

end Lantern.Proofs.ARM64.WeighJustificationAndFinalization
