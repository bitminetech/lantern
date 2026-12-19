import LanternProofs.ConsolidationsArithmetic
import LanternProofs.ConsolidationsFold
import LanternProofs.ARM64.ProcessPendingConsolidations.Branches

namespace Lantern.Proofs.ARM64.ProcessPendingConsolidations

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.ProcessPendingConsolidations
open Lantern.Proofs.ProcessPendingConsolidations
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

variable {xs : Array UInt64}
variable {j : Nat}
def finishLog (e : Env) (a : Args) : List Event := [
    ev e 48 (rd (queueField a+8) 8),
    ev e 49,
    ev e 50]


theorem runFinish (ha : admitted e m a) (he : Entry m a)
    (read : Progress m a s.mem.read8 xs)
    (h : Ready e 48 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (ticket a idx))
    (g2 : get s 2 = addr (a.count - idx))
    (g3 : get s 3 = addr (a.out))
    (g4 : get s 4 = addr (following a))
    (g11 : get s 11 = addr (queueField a))
    (g10 : get s 10 = addr (field a)) :
    ∃ t, Ready e (if a.count - idx = a.count then 63 else 51) t ∧
      Segment e s t (finishLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 1 = addr (ticket a idx) ∧
      get t 2 = addr (a.count - idx) ∧
      get t 3 = addr (a.out) ∧
      get t 4 = addr (following a) ∧
      get t 11 = addr (queueField a) ∧
      get t 10 = addr (field a) := by
  let s48 := s
  have h48 : Ready e 48 s48 := h
  have b48 : s48.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s49,h49,p48,x48,r48,m48⟩ := readAt ha h48 (by decide) 8 11 8 (by decide) rfl
    (inRead ha h48 (queueSpan he (off:=8) (by decide)).fit (queueSpan he (off:=8) (by decide)).rd)
    (by rw [g11];exact (BitVec.ofNat_add (queueField a) 8).symm) (a.count) (by rw [b48];exact (read.read (queueSpan he (off:=8) (by decide)).toInput).trans he.pendingCount)
  have b49 : s49.mem.read8 = s.mem.read8 := by rw [m48]
  obtain ⟨s50,h50,p49,flags49,m49,r49⟩ := compareStep ha h49 (by decide) 2 8 rfl
  have b50 : s50.mem.read8 = s.mem.read8 := by rw [m49];exact b49
  obtain ⟨s51,h51,p50,m50,r50⟩ := branch ha h50 (by decide) (j:=63) .EQ 52
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (a.count - idx = a.count)
    (by rw [flags49,r48 2 (by decide) (by decide),g2,x48];simp only [ConditionHolds,subZ];exact wordEq (remainingLt he idx) (countLt he))
  have b51 : s51.mem.read8 = s.mem.read8 := by rw [m50];exact b50
  exact ⟨_,
    h51,
    ((p48.join p49).join p50),
    b51,
    (by rw [r50 0, r49 0, r48 0 (by decide) (by decide), g0]),
    (by rw [r50 1, r49 1, r48 1 (by decide) (by decide), g1]),
    (by rw [r50 2, r49 2, r48 2 (by decide) (by decide), g2]),
    (by rw [r50 3, r49 3, r48 3 (by decide) (by decide), g3]),
    (by rw [r50 4, r49 4, r48 4 (by decide) (by decide), g4]),
    (by rw [r50 11, r49 11, r48 11 (by decide) (by decide), g11]),
    (by rw [r50 10, r49 10, r48 10 (by decide) (by decide), g10])⟩

end Lantern.Proofs.ARM64.ProcessPendingConsolidations
