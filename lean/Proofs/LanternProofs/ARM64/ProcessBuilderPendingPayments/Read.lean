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
def readLog (e : Env) (a : Args) (idx : Nat) : List Event := [
    ev e 80 (rd (pay a (7*slots a + idx)) 8)]


theorem runRead (ha : admitted e m a) (he : Entry m a)
    (load : u64At s.mem.read8 (pay a (7*slots a + idx)) = (a.words (7*slots a + idx)).toNat)
    (_hi : idx < 7*slots a)
    (h : Ready e 80 s)
    (g0 : get s 0 = addr (pay a idx))
    (g1 : get s 1 = addr (pay a (7*slots a + idx)))
    (g2 : get s 2 = addr (7*slots a - idx))
    (g3 : get s 3 = addr (a.out)) :
    ∃ t, Ready e 81 t ∧
      Segment e s t (readLog e a idx) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (pay a idx) ∧
      get t 1 = addr (pay a (7*slots a + idx)) ∧
      get t 2 = addr (7*slots a - idx) ∧
      get t 3 = addr (a.out) ∧
      get t 8 = addr ((a.words (7*slots a + idx)).toNat) := by
  let s80 := s
  have h80 : Ready e 80 s80 := h
  have b80 : s80.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s81,h81,p80,x80,r80,m80⟩ := readAt ha h80 (by decide) 8 1 0 (by decide) rfl
    (inRead ha h80 (paySpan he (i:=(7*slots a + idx)) (by omega)).fit (paySpan he (i:=(7*slots a + idx)) (by omega)).rd)
    (by rw [g1];exact BitVec.add_zero _) ((a.words (7*slots a + idx)).toNat) (by rw [b80];exact load)
  have b81 : s81.mem.read8 = s.mem.read8 := by rw [m80]
  exact ⟨_,
    h81,
    p80,
    b81,
    (by rw [r80 0 (by decide) (by decide), g0]),
    (by rw [r80 1 (by decide) (by decide), g1]),
    (by rw [r80 2 (by decide) (by decide), g2]),
    (by rw [r80 3 (by decide) (by decide), g3]),
    x80⟩

end Lantern.Proofs.ARM64.ProcessBuilderPendingPayments
