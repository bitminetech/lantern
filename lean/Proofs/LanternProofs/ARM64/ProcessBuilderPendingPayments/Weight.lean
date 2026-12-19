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
def weightLog (e : Env) (a : Args) (idx : Nat) : List Event := [
    ev e 57 (rd (pay a (7 * idx)) 8),
    ev e 58,
    ev e 59]


theorem runWeight (ha : admitted e m a) (he : Entry m a)
    (load : u64At s.mem.read8 (pay a (7 * idx)) = weight a idx)
    (_hi : idx < slots a)
    (ok : total a < 2^64)
    (h : Ready e 57 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (pay a (7 * idx)))
    (g2 : get s 2 = addr (slots a - idx))
    (g3 : get s 3 = addr (a.out))
    (g4 : get s 4 = addr (quorum a))
    (g5 : get s 5 = addr (entryAt a (a.count+k)))
    (g6 : get s 6 = addr (a.count+k))
    (g11 : get s 11 = addr (header a)) :
    ∃ t, Ready e (if weight a idx < quorum a then 72 else 60) t ∧
      Segment e s t (weightLog e a idx) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 1 = addr (pay a (7 * idx)) ∧
      get t 2 = addr (slots a - idx) ∧
      get t 3 = addr (a.out) ∧
      get t 4 = addr (quorum a) ∧
      get t 5 = addr (entryAt a (a.count+k)) ∧
      get t 6 = addr (a.count+k) ∧
      get t 11 = addr (header a) := by
  let s57 := s
  have h57 : Ready e 57 s57 := h
  have b57 : s57.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s58,h58,p57,x57,r57,m57⟩ := readAt ha h57 (by decide) 8 1 0 (by decide) rfl
    (inRead ha h57 (paySpan he (i:=7 * idx) (by omega)).fit (paySpan he (i:=7 * idx) (by omega)).rd)
    (by rw [g1];exact BitVec.add_zero _) (weight a idx) (by rw [b57];exact load)
  have b58 : s58.mem.read8 = s.mem.read8 := by rw [m57]
  obtain ⟨s59,h59,p58,flags58,m58,r58⟩ := compareStep ha h58 (by decide) 8 4 rfl
  have b59 : s59.mem.read8 = s.mem.read8 := by rw [m58];exact b58
  obtain ⟨s60,h60,p59,m59,r59⟩ := branch ha h59 (by decide) (j:=72) .CC 52
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (weight a idx < quorum a)
    (by rw [flags58,subZero,x57,r57 4 (by decide) (by decide),g4,addrVal (show weight a idx < 2^64 from (a.words _).toNat_lt),addrVal (quorumLt a ok)])
  have b60 : s60.mem.read8 = s.mem.read8 := by rw [m59];exact b59
  exact ⟨_,
    h60,
    ((p57.join p58).join p59),
    b60,
    (by rw [r59 0, r58 0, r57 0 (by decide) (by decide), g0]),
    (by rw [r59 1, r58 1, r57 1 (by decide) (by decide), g1]),
    (by rw [r59 2, r58 2, r57 2 (by decide) (by decide), g2]),
    (by rw [r59 3, r58 3, r57 3 (by decide) (by decide), g3]),
    (by rw [r59 4, r58 4, r57 4 (by decide) (by decide), g4]),
    (by rw [r59 5, r58 5, r57 5 (by decide) (by decide), g5]),
    (by rw [r59 6, r58 6, r57 6 (by decide) (by decide), g6]),
    (by rw [r59 11, r58 11, r57 11 (by decide) (by decide), g11])⟩

end Lantern.Proofs.ARM64.ProcessBuilderPendingPayments
