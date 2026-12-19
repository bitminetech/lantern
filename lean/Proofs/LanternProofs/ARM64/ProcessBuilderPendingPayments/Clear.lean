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
def clearLog (e : Env) (a : Args) (idx : Nat) : List Event := [
    ev e 82 (wr (pay a (7*slots a + idx)) 8)]


theorem runClear (ha : admitted e m a) (he : Entry m a)
    (_hi : idx < 7*slots a)
    (h : Ready e 82 s)
    (g0 : get s 0 = addr (pay a idx))
    (g1 : get s 1 = addr (pay a (7*slots a + idx)))
    (g2 : get s 2 = addr (7*slots a - idx))
    (g3 : get s 3 = addr (a.out)) :
    ∃ t, Ready e 83 t ∧
      Segment e s t (clearLog e a idx) ∧
      Wrote s.mem.read8 t.mem.read8 (pay a (7*slots a + idx)) 8 (0) ∧
      get t 0 = addr (pay a idx) ∧
      get t 1 = addr (pay a (7*slots a + idx)) ∧
      get t 2 = addr (7*slots a - idx) ∧
      get t 3 = addr (a.out) := by
  let s82 := s
  have h82 : Ready e 82 s82 := h
  have b82 : s82.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s83,h83,p82,wr82,r82⟩ := publish ha h82 (by decide)
    (paySpan he (i:=(7*slots a + idx)) (by omega)).fit (paySpan he (i:=(7*slots a + idx)) (by omega)).wr 31 1 0 rfl
    (by rw [g1];exact BitVec.add_zero _) (v:=0) (by decide) (by rw [ite_eq_left rfl];exact (by rfl))
  rw [b82] at wr82
  have b83 := wr82
  exact ⟨_,
    h83,
    p82,
    b83,
    (by rw [r82 0, g0]),
    (by rw [r82 1, g1]),
    (by rw [r82 2, g2]),
    (by rw [r82 3, g3])⟩

end Lantern.Proofs.ARM64.ProcessBuilderPendingPayments
