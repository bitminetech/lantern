import LanternProofs.GetBuilderWithdrawals
import LanternProofs.ARM64.GetBuilderWithdrawals.Branches

namespace Lantern.Proofs.ARM64.GetBuilderWithdrawals

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.GetBuilderWithdrawals
open Lantern.Proofs.GetBuilderWithdrawals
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

def testLog (e : Env) (_a : Args) : List Event := [
    ev e 27]


theorem runTest (ha : admitted e m a)
    (hn : n < 2^64)
    (h : Ready e 27 s) (orig : Bank m a (5 + idx*6) s.mem.read8)
    (g0 : get s 0 = addr (source a idx))
    (g1 : get s 1 = addr (a.first + idx))
    (g2 : get s 2 = addr (n))
    (g3 : get s 3 = addr (dest a idx)) :
    ∃ t, Ready e (if n = 0 then 45 else 28) t ∧
      Segment e s t (testLog e a) ∧
      Bank m a (5 + idx*6) t.mem.read8 ∧
      get t 0 = addr (source a idx) ∧
      get t 1 = addr (a.first + idx) ∧
      get t 2 = addr (n) ∧
      get t 3 = addr (dest a idx) := by
  let s27 := s
  have h27 : Ready e 27 s27 := h
  have b27 : Bank m a (5 + idx*6) s27.mem.read8 := orig
  obtain ⟨s28,h28,p27,m27,r27⟩ := cbz ha h27 (by decide) (j:=45) 2 72
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (n = 0)
    (by rw [g2];exact AddBuilderToRegistry.addrZero hn)
  have b28 : Bank m a (5 + idx*6) s28.mem.read8 := by rw [m27];exact b27
  exact ⟨_,
    h28,
    p27,
    b28,
    (by rw [r27 0, g0]),
    (by rw [r27 1, g1]),
    (by rw [r27 2, g2]),
    (by rw [r27 3, g3])⟩

end Lantern.Proofs.ARM64.GetBuilderWithdrawals
