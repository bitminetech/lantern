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
def put2Log (e : Env) (a : Args) (k : Nat) : List Event := [
    ev e 65 (wr (entryAt a (a.count+k)+8*2) 8)]


theorem runPut2 (ha : admitted e m a) (he : Entry m a)
    (en : sufficient a)
    (hk : k < slots a)
    (h : Ready e 65 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (pay a (7 * idx)))
    (g2 : get s 2 = addr (slots a - idx))
    (g3 : get s 3 = addr (a.out))
    (g4 : get s 4 = addr (quorum a))
    (g5 : get s 5 = addr (entryAt a (a.count+k)))
    (g6 : get s 6 = addr (a.count+k))
    (g11 : get s 11 = addr (header a))
    (g8 : get s 8 = addr ((a.words (7 * idx+1+2)).toNat)) :
    ∃ t, Ready e 66 t ∧
      Segment e s t (put2Log e a k) ∧
      Wrote s.mem.read8 t.mem.read8 (entryAt a (a.count+k)+8*2) 8 ((a.words (7 * idx+1+2)).toNat) ∧
      get t 0 = addr (a.state) ∧
      get t 1 = addr (pay a (7 * idx)) ∧
      get t 2 = addr (slots a - idx) ∧
      get t 3 = addr (a.out) ∧
      get t 4 = addr (quorum a) ∧
      get t 5 = addr (entryAt a (a.count+k)) ∧
      get t 6 = addr (a.count+k) ∧
      get t 11 = addr (header a) := by
  let s65 := s
  have h65 : Ready e 65 s65 := h
  have b65 : s65.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s66,h66,p65,wr65,r65⟩ := publish ha h65 (by decide)
    (dstSpan he en hk (j:=2) (by decide)).fit (dstSpan he en hk (j:=2) (by decide)).wr 8 5 16 rfl
    (by rw [g5];apply plusAddr (y:=16);omega) (v:=(a.words (7 * idx+1+2)).toNat) (a.words (7 * idx+1+2)).toNat_lt (by rw [ite_eq_right (by decide)];exact g8)
  rw [b65] at wr65
  have b66 := wr65
  exact ⟨_,
    h66,
    p65,
    b66,
    (by rw [r65 0, g0]),
    (by rw [r65 1, g1]),
    (by rw [r65 2, g2]),
    (by rw [r65 3, g3]),
    (by rw [r65 4, g4]),
    (by rw [r65 5, g5]),
    (by rw [r65 6, g6]),
    (by rw [r65 11, g11])⟩

end Lantern.Proofs.ARM64.ProcessBuilderPendingPayments
