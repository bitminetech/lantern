import LanternProofs.BuilderPaymentsArithmetic
import LanternProofs.BuilderPaymentsRotation
import LanternProofs.ARM64.ProcessBuilderPendingPayments.Branches

namespace Lantern.Proofs.ARM64.ProcessBuilderPendingPayments

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.ProcessBuilderPendingPayments
open Lantern.Proofs.ProcessBuilderPendingPayments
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

variable {acc : Nat}
def testLog (e : Env) (_a : Args) : List Event := [
    ev e 29]


theorem runTest (ha : admitted e m a) (he : Entry m a)
    (h : Ready e 29 s)
    (g0 : get s 0 = addr (a.state))
    (g3 : get s 3 = addr (a.out))
    (g5 : get s 5 = addr (entryAt a a.count))
    (g6 : get s 6 = addr (a.count))
    (g11 : get s 11 = addr (header a))
    (g4 : get s 4 = addr (a.validators - idx))
    (g1 : get s 1 = addr (record a idx))
    (g2 : get s 2 = addr (current a))
    (g7 : get s 7 = addr (acc)) :
    ∃ t, Ready e (if a.validators - idx = 0 then 42 else 30) t ∧
      Segment e s t (testLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 3 = addr (a.out) ∧
      get t 5 = addr (entryAt a a.count) ∧
      get t 6 = addr (a.count) ∧
      get t 11 = addr (header a) ∧
      get t 4 = addr (a.validators - idx) ∧
      get t 1 = addr (record a idx) ∧
      get t 2 = addr (current a) ∧
      get t 7 = addr (acc) := by
  let s29 := s
  have h29 : Ready e 29 s29 := h
  have b29 : s29.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s30,h30,p29,m29,r29⟩ := cbz ha h29 (by decide) (j:=42) 4 (52)
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (a.validators - idx = 0)
    (by rw [g4];exact addrZero (leftLt he idx))
  have b30 : s30.mem.read8 = s.mem.read8 := by rw [m29]
  exact ⟨_,
    h30,
    p29,
    b30,
    (by rw [r29 0, g0]),
    (by rw [r29 3, g3]),
    (by rw [r29 5, g5]),
    (by rw [r29 6, g6]),
    (by rw [r29 11, g11]),
    (by rw [r29 4, g4]),
    (by rw [r29 1, g1]),
    (by rw [r29 2, g2]),
    (by rw [r29 7, g7])⟩

end Lantern.Proofs.ARM64.ProcessBuilderPendingPayments
