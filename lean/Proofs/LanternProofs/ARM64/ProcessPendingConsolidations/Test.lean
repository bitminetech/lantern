import LanternProofs.ConsolidationsArithmetic
import LanternProofs.ConsolidationsFold
import LanternProofs.ARM64.ProcessPendingConsolidations.Branches

namespace Lantern.Proofs.ARM64.ProcessPendingConsolidations

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.ProcessPendingConsolidations
open Lantern.Proofs.ProcessPendingConsolidations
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

variable {xs : Array UInt64}
variable {j : Nat}
def testLog (e : Env) (_a : Args) : List Event := [
    ev e 12]


theorem runTest (ha : admitted e m a) (he : Entry m a)
    (h : Ready e 12 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (ticket a idx))
    (g2 : get s 2 = addr (a.count - idx))
    (g3 : get s 3 = addr (a.out))
    (g4 : get s 4 = addr (following a))
    (g11 : get s 11 = addr (queueField a))
    (g10 : get s 10 = addr (field a)) :
    ∃ t, Ready e (if a.count - idx = 0 then 48 else 13) t ∧
      Segment e s t (testLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 1 = addr (ticket a idx) ∧
      get t 2 = addr (a.count - idx) ∧
      get t 3 = addr (a.out) ∧
      get t 4 = addr (following a) ∧
      get t 11 = addr (queueField a) ∧
      get t 10 = addr (field a) := by
  let s12 := s
  have h12 : Ready e 12 s12 := h
  have b12 : s12.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s13,h13,p12,m12,r12⟩ := cbz ha h12 (by decide) (j:=48) 2 144
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (a.count - idx = 0)
    (by rw [g2];exact addrZero (remainingLt he idx))
  have b13 : s13.mem.read8 = s.mem.read8 := by rw [m12]
  exact ⟨_,
    h13,
    p12,
    b13,
    (by rw [r12 0, g0]),
    (by rw [r12 1, g1]),
    (by rw [r12 2, g2]),
    (by rw [r12 3, g3]),
    (by rw [r12 4, g4]),
    (by rw [r12 11, g11]),
    (by rw [r12 10, g10])⟩

end Lantern.Proofs.ARM64.ProcessPendingConsolidations
