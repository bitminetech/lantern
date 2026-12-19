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
def checkhitLog (e : Env) (_a : Args) : List Event := [
    ev e 63]


theorem runCheckHit (ha : admitted e m a) (he : Entry m a)
    (h : Ready e 63 s)
    (g0 : get s 0 = addr (source a idx))
    (g1 : get s 1 = addr (biasPtr a))
    (g2 : get s 2 = addr (recovery a))
    (g3 : get s 3 = addr (a.out))
    (g4 : get s 4 = addr (current a))
    (g5 : get s 5 = addr (atFlag a idx))
    (g6 : get s 6 = addr (dest a idx))
    (g7 : get s 7 = addr (a.validators - idx))
    (g8 : get s 8 = addr (n)) :
    ∃ t, Ready e (if biasPtr a = 0 then 80 else 64) t ∧
      Segment e s t (checkhitLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (source a idx) ∧
      get t 1 = addr (biasPtr a) ∧
      get t 2 = addr (recovery a) ∧
      get t 3 = addr (a.out) ∧
      get t 4 = addr (current a) ∧
      get t 5 = addr (atFlag a idx) ∧
      get t 6 = addr (dest a idx) ∧
      get t 7 = addr (a.validators - idx) ∧
      get t 8 = addr (n) := by
  let s63 := s
  have h63 : Ready e 63 s63 := h
  have b63 : s63.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s64,h64,p63,m63,r63⟩ := cbz ha h63 (by decide) (j:=80) 1 68
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (biasPtr a = 0)
    (by rw [g1];exact addrZero (ptrLt he))
  have b64 : s64.mem.read8 = s.mem.read8 := by rw [m63]
  exact ⟨_,
    h64,
    p63,
    b64,
    (by rw [r63 0, g0]),
    (by rw [r63 1, g1]),
    (by rw [r63 2, g2]),
    (by rw [r63 3, g3]),
    (by rw [r63 4, g4]),
    (by rw [r63 5, g5]),
    (by rw [r63 6, g6]),
    (by rw [r63 7, g7]),
    (by rw [r63 8, g8])⟩

end Lantern.Proofs.ARM64.ProcessInactivityUpdates
