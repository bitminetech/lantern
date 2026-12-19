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
def countLog (e : Env) (a : Args) : List Event := [
    ev e 75 (wr (header a+8) 8)]


theorem runCount (ha : admitted e m a) (he : Entry m a)
    (en : sufficient a)
    (h : Ready e 75 s)
    (g0 : get s 0 = addr (a.state))
    (g3 : get s 3 = addr (a.out))
    (g1 : get s 1 = addr (pay a (7*slots a)))
    (g6 : get s 6 = addr (finalCount a))
    (g11 : get s 11 = addr (header a)) :
    ∃ t, Ready e 76 t ∧
      Segment e s t (countLog e a) ∧
      Wrote s.mem.read8 t.mem.read8 (header a+8) 8 (finalCount a) ∧
      get t 0 = addr (a.state) ∧
      get t 3 = addr (a.out) ∧
      get t 1 = addr (pay a (7*slots a)) := by
  let s75 := s
  have h75 : Ready e 75 s75 := h
  have b75 : s75.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s76,h76,p75,wr75,r75⟩ := publish ha h75 (by decide)
    (countSpan he).fit (countSpan he).wr 6 11 8 rfl
    (by rw [g11];apply plusAddr (y:=8);omega) (v:=finalCount a) (finalLt he en) (by rw [ite_eq_right (by decide)];exact g6)
  rw [b75] at wr75
  have b76 := wr75
  exact ⟨_,
    h76,
    p75,
    b76,
    (by rw [r75 0, g0]),
    (by rw [r75 3, g3]),
    (by rw [r75 1, g1])⟩

end Lantern.Proofs.ARM64.ProcessBuilderPendingPayments
