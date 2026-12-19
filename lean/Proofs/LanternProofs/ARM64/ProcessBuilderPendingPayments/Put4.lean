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
def put4Log (e : Env) (a : Args) (k : Nat) : List Event := [
    ev e 69 (wr (entryAt a (a.count+k)+8*4) 8)]


theorem runPut4 (ha : admitted e m a) (he : Entry m a)
    (en : sufficient a)
    (hk : k < slots a)
    (h : Ready e 69 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (pay a (7 * idx)))
    (g2 : get s 2 = addr (slots a - idx))
    (g3 : get s 3 = addr (a.out))
    (g4 : get s 4 = addr (quorum a))
    (g5 : get s 5 = addr (entryAt a (a.count+k)))
    (g6 : get s 6 = addr (a.count+k))
    (g11 : get s 11 = addr (header a))
    (g8 : get s 8 = addr ((a.words (7 * idx+1+4)).toNat)) :
    ∃ t, Ready e 70 t ∧
      Segment e s t (put4Log e a k) ∧
      Wrote s.mem.read8 t.mem.read8 (entryAt a (a.count+k)+8*4) 8 ((a.words (7 * idx+1+4)).toNat) ∧
      get t 0 = addr (a.state) ∧
      get t 1 = addr (pay a (7 * idx)) ∧
      get t 2 = addr (slots a - idx) ∧
      get t 3 = addr (a.out) ∧
      get t 4 = addr (quorum a) ∧
      get t 5 = addr (entryAt a (a.count+k)) ∧
      get t 6 = addr (a.count+k) ∧
      get t 11 = addr (header a) := by
  let s69 := s
  have h69 : Ready e 69 s69 := h
  have b69 : s69.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s70,h70,p69,wr69,r69⟩ := publish ha h69 (by decide)
    (dstSpan he en hk (j:=4) (by decide)).fit (dstSpan he en hk (j:=4) (by decide)).wr 8 5 32 rfl
    (by rw [g5];apply plusAddr (y:=32);omega) (v:=(a.words (7 * idx+1+4)).toNat) (a.words (7 * idx+1+4)).toNat_lt (by rw [ite_eq_right (by decide)];exact g8)
  rw [b69] at wr69
  have b70 := wr69
  exact ⟨_,
    h70,
    p69,
    b70,
    (by rw [r69 0, g0]),
    (by rw [r69 1, g1]),
    (by rw [r69 2, g2]),
    (by rw [r69 3, g3]),
    (by rw [r69 4, g4]),
    (by rw [r69 5, g5]),
    (by rw [r69 6, g6]),
    (by rw [r69 11, g11])⟩

end Lantern.Proofs.ARM64.ProcessBuilderPendingPayments
