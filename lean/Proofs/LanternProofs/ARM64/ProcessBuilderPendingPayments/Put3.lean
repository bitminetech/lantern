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
def put3Log (e : Env) (a : Args) (k : Nat) : List Event := [
    ev e 67 (wr (entryAt a (a.count+k)+8*3) 8)]


theorem runPut3 (ha : admitted e m a) (he : Entry m a)
    (en : sufficient a)
    (hk : k < slots a)
    (h : Ready e 67 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (pay a (7 * idx)))
    (g2 : get s 2 = addr (slots a - idx))
    (g3 : get s 3 = addr (a.out))
    (g4 : get s 4 = addr (quorum a))
    (g5 : get s 5 = addr (entryAt a (a.count+k)))
    (g6 : get s 6 = addr (a.count+k))
    (g11 : get s 11 = addr (header a))
    (g8 : get s 8 = addr ((a.words (7 * idx+1+3)).toNat)) :
    ∃ t, Ready e 68 t ∧
      Segment e s t (put3Log e a k) ∧
      Wrote s.mem.read8 t.mem.read8 (entryAt a (a.count+k)+8*3) 8 ((a.words (7 * idx+1+3)).toNat) ∧
      get t 0 = addr (a.state) ∧
      get t 1 = addr (pay a (7 * idx)) ∧
      get t 2 = addr (slots a - idx) ∧
      get t 3 = addr (a.out) ∧
      get t 4 = addr (quorum a) ∧
      get t 5 = addr (entryAt a (a.count+k)) ∧
      get t 6 = addr (a.count+k) ∧
      get t 11 = addr (header a) := by
  let s67 := s
  have h67 : Ready e 67 s67 := h
  have b67 : s67.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s68,h68,p67,wr67,r67⟩ := publish ha h67 (by decide)
    (dstSpan he en hk (j:=3) (by decide)).fit (dstSpan he en hk (j:=3) (by decide)).wr 8 5 24 rfl
    (by rw [g5];apply plusAddr (y:=24);omega) (v:=(a.words (7 * idx+1+3)).toNat) (a.words (7 * idx+1+3)).toNat_lt (by rw [ite_eq_right (by decide)];exact g8)
  rw [b67] at wr67
  have b68 := wr67
  exact ⟨_,
    h68,
    p67,
    b68,
    (by rw [r67 0, g0]),
    (by rw [r67 1, g1]),
    (by rw [r67 2, g2]),
    (by rw [r67 3, g3]),
    (by rw [r67 4, g4]),
    (by rw [r67 5, g5]),
    (by rw [r67 6, g6]),
    (by rw [r67 11, g11])⟩

end Lantern.Proofs.ARM64.ProcessBuilderPendingPayments
