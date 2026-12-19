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
def copytestLog (e : Env) (_a : Args) : List Event := [
    ev e 54]


theorem runCopyTest (ha : admitted e m a) (he : Entry m a)
    (h : Ready e 54 s)
    (g0 : get s 0 = addr (ticket a j))
    (g1 : get s 1 = addr (ticket a idx))
    (g2 : get s 2 = addr (a.count - idx))
    (g3 : get s 3 = addr (a.out)) :
    ∃ t, Ready e (if a.count - idx = 0 then 63 else 55) t ∧
      Segment e s t (copytestLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (ticket a j) ∧
      get t 1 = addr (ticket a idx) ∧
      get t 2 = addr (a.count - idx) ∧
      get t 3 = addr (a.out) := by
  let s54 := s
  have h54 : Ready e 54 s54 := h
  have b54 : s54.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s55,h55,p54,m54,r54⟩ := cbz ha h54 (by decide) (j:=63) 2 36
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (a.count - idx = 0)
    (by rw [g2];exact addrZero (remainingLt he idx))
  have b55 : s55.mem.read8 = s.mem.read8 := by rw [m54]
  exact ⟨_,
    h55,
    p54,
    b55,
    (by rw [r54 0, g0]),
    (by rw [r54 1, g1]),
    (by rw [r54 2, g2]),
    (by rw [r54 3, g3])⟩

end Lantern.Proofs.ARM64.ProcessPendingConsolidations
