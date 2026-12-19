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

def currenttestLog (e : Env) (_a : Args) : List Event := [
    ev e 40,
    ev e 41]


theorem runCurrentTest (ha : admitted e m a) (_he : Entry m a)
    (ok : (a.right.toNat+a.right.toNat)+a.right.toNat < 2^64 ∧ (a.total.toNat+a.total.toNat) < 2^64)
    (h : Ready e 40 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr ((a.total.toNat+a.total.toNat)))
    (g2 : get s 2 = addr (prevPick a))
    (g4 : get s 4 = addr (a.out))
    (g5 : get s 5 = addr (current a))
    (g6 : get s 6 = addr (before a))
    (g7 : get s 7 = addr (header a))
    (g8 : get s 8 = addr ((a.right.toNat+a.right.toNat)+a.right.toNat)) :
    ∃ t, Ready e (if (a.right.toNat+a.right.toNat)+a.right.toNat < (a.total.toNat+a.total.toNat) then 53 else 42) t ∧
      Segment e s t (currenttestLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 2 = addr (prevPick a) ∧
      get t 4 = addr (a.out) ∧
      get t 5 = addr (current a) ∧
      get t 6 = addr (before a) ∧
      get t 7 = addr (header a) := by
  let s40 := s
  have h40 : Ready e 40 s40 := h
  have b40 : s40.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s41,h41,p40,flags40,m40,r40⟩ := compareStep ha h40 (by decide) 8 1 rfl
  have b41 : s41.mem.read8 = s.mem.read8 := by rw [m40]
  obtain ⟨s42,h42,p41,m41,r41⟩ := branch ha h41 (by decide) (j:=53) .CC 48
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl ((a.right.toNat+a.right.toNat)+a.right.toNat < (a.total.toNat+a.total.toNat))
    (by rw [flags40,subZero,g8,g1,addrVal ok.1,addrVal ok.2])
  have b42 : s42.mem.read8 = s.mem.read8 := by rw [m41];exact b41
  exact ⟨_,
    h42,
    (p40.join p41),
    b42,
    (by rw [r41 0, r40 0, g0]),
    (by rw [r41 2, r40 2, g2]),
    (by rw [r41 4, r40 4, g4]),
    (by rw [r41 5, r40 5, g5]),
    (by rw [r41 6, r40 6, g6]),
    (by rw [r41 7, r40 7, g7])⟩

end Lantern.Proofs.ARM64.WeighJustificationAndFinalization
