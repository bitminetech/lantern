import LanternProofs.InactivityArithmetic
import LanternProofs.InactivityFold
import LanternProofs.ARM64.ProcessInactivityUpdates.Branches

namespace Lantern.Proofs.ARM64.ProcessInactivityUpdates

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.ProcessInactivityUpdates
open Lantern.Proofs.ProcessInactivityUpdates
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



variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)
open EthLib.Consensus (hasFlag)
def missLog (e : Env) (_a : Args) : List Event := [
    ev e 56]


theorem runMiss (ha : admitted e m a) (he : Entry m a)
    (h : Ready e 56 s)
    (g0 : get s 0 = addr (source a idx))
    (g1 : get s 1 = addr (biasPtr a))
    (g2 : get s 2 = addr (recovery a))
    (g3 : get s 3 = addr (a.out))
    (g4 : get s 4 = addr (current a))
    (g5 : get s 5 = addr (atFlag a idx))
    (g6 : get s 6 = addr (dest a idx))
    (g7 : get s 7 = addr (a.validators - idx)) :
    ∃ t, Ready e (if biasPtr a = 0 then 80 else 57) t ∧
      Segment e s t (missLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (source a idx) ∧
      get t 1 = addr (biasPtr a) ∧
      get t 2 = addr (recovery a) ∧
      get t 3 = addr (a.out) ∧
      get t 4 = addr (current a) ∧
      get t 5 = addr (atFlag a idx) ∧
      get t 6 = addr (dest a idx) ∧
      get t 7 = addr (a.validators - idx) := by
  let s56 := s
  have h56 : Ready e 56 s56 := h
  have b56 : s56.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s57,h57,p56,m56,r56⟩ := cbz ha h56 (by decide) (j:=80) 1 96
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (biasPtr a = 0)
    (by rw [g1];exact addrZero (ptrLt he))
  have b57 : s57.mem.read8 = s.mem.read8 := by rw [m56]
  exact ⟨_,
    h57,
    p56,
    b57,
    (by rw [r56 0, g0]),
    (by rw [r56 1, g1]),
    (by rw [r56 2, g2]),
    (by rw [r56 3, g3]),
    (by rw [r56 4, g4]),
    (by rw [r56 5, g5]),
    (by rw [r56 6, g6]),
    (by rw [r56 7, g7])⟩

end Lantern.Proofs.ARM64.ProcessInactivityUpdates
