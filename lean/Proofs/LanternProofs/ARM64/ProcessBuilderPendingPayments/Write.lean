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
def writeLog (e : Env) (a : Args) (idx : Nat) : List Event := [
    ev e 81 (wr (pay a idx) 8)]


theorem runWrite (ha : admitted e m a) (he : Entry m a)
    (_hi : idx < 7*slots a)
    (h : Ready e 81 s)
    (g0 : get s 0 = addr (pay a idx))
    (g1 : get s 1 = addr (pay a (7*slots a + idx)))
    (g2 : get s 2 = addr (7*slots a - idx))
    (g3 : get s 3 = addr (a.out))
    (g8 : get s 8 = addr ((a.words (7*slots a + idx)).toNat)) :
    ∃ t, Ready e 82 t ∧
      Segment e s t (writeLog e a idx) ∧
      Wrote s.mem.read8 t.mem.read8 (pay a idx) 8 ((a.words (7*slots a + idx)).toNat) ∧
      get t 0 = addr (pay a idx) ∧
      get t 1 = addr (pay a (7*slots a + idx)) ∧
      get t 2 = addr (7*slots a - idx) ∧
      get t 3 = addr (a.out) := by
  let s81 := s
  have h81 : Ready e 81 s81 := h
  have b81 : s81.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s82,h82,p81,wr81,r81⟩ := publish ha h81 (by decide)
    (paySpan he (i:=idx) (by omega)).fit (paySpan he (i:=idx) (by omega)).wr 8 0 0 rfl
    (by rw [g0];exact BitVec.add_zero _) (v:=(a.words (7*slots a + idx)).toNat) (a.words (7*slots a + idx)).toNat_lt (by rw [ite_eq_right (by decide)];exact g8)
  rw [b81] at wr81
  have b82 := wr81
  exact ⟨_,
    h82,
    p81,
    b82,
    (by rw [r81 0, g0]),
    (by rw [r81 1, g1]),
    (by rw [r81 2, g2]),
    (by rw [r81 3, g3])⟩

end Lantern.Proofs.ARM64.ProcessBuilderPendingPayments
