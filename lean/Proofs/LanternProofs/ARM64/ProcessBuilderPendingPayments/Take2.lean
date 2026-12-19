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
def take2Log (e : Env) (a : Args) (idx : Nat) : List Event := [
    ev e 64 (rd (pay a (7 * idx+1+2)) 8)]


theorem runTake2 (ha : admitted e m a) (he : Entry m a)
    (load : u64At s.mem.read8 (pay a (7 * idx+1+2)) = (a.words (7 * idx+1+2)).toNat)
    (_hi : idx < slots a)
    (h : Ready e 64 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (pay a (7 * idx)))
    (g2 : get s 2 = addr (slots a - idx))
    (g3 : get s 3 = addr (a.out))
    (g4 : get s 4 = addr (quorum a))
    (g5 : get s 5 = addr (entryAt a (a.count+k)))
    (g6 : get s 6 = addr (a.count+k))
    (g11 : get s 11 = addr (header a)) :
    ∃ t, Ready e 65 t ∧
      Segment e s t (take2Log e a idx) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 1 = addr (pay a (7 * idx)) ∧
      get t 2 = addr (slots a - idx) ∧
      get t 3 = addr (a.out) ∧
      get t 4 = addr (quorum a) ∧
      get t 5 = addr (entryAt a (a.count+k)) ∧
      get t 6 = addr (a.count+k) ∧
      get t 11 = addr (header a) ∧
      get t 8 = addr ((a.words (7 * idx+1+2)).toNat) := by
  let s64 := s
  have h64 : Ready e 64 s64 := h
  have b64 : s64.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s65,h65,p64,x64,r64,m64⟩ := readAt ha h64 (by decide) 8 1 24 (by decide) rfl
    (inRead ha h64 (paySpan he (i:=7 * idx+1+2) (by omega)).fit (paySpan he (i:=7 * idx+1+2) (by omega)).rd)
    (by rw [g1];apply plusAddr (y:=24);unfold pay;omega) ((a.words (7 * idx+1+2)).toNat) (by rw [b64];exact load)
  have b65 : s65.mem.read8 = s.mem.read8 := by rw [m64]
  exact ⟨_,
    h65,
    p64,
    b65,
    (by rw [r64 0 (by decide) (by decide), g0]),
    (by rw [r64 1 (by decide) (by decide), g1]),
    (by rw [r64 2 (by decide) (by decide), g2]),
    (by rw [r64 3 (by decide) (by decide), g3]),
    (by rw [r64 4 (by decide) (by decide), g4]),
    (by rw [r64 5 (by decide) (by decide), g5]),
    (by rw [r64 6 (by decide) (by decide), g6]),
    (by rw [r64 11 (by decide) (by decide), g11]),
    x64⟩

end Lantern.Proofs.ARM64.ProcessBuilderPendingPayments
