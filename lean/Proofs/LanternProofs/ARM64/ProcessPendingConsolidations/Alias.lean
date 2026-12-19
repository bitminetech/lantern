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
def aliasLog (e : Env) (a : Args) (idx : Nat) : List Event := [
    ev e 23 (rd (ticket a idx+8) 8),
    ev e 24,
    ev e 25]


theorem runAlias (ha : admitted e m a) (he : Entry m a)
    (read : Progress m a s.mem.read8 xs)
    (hi : idx < a.count)
    (h : Ready e 23 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (ticket a idx))
    (g2 : get s 2 = addr (a.count - idx))
    (g3 : get s 3 = addr (a.out))
    (g4 : get s 4 = addr (following a))
    (g11 : get s 11 = addr (queueField a))
    (g10 : get s 10 = addr (field a))
    (g7 : get s 7 = addr (src a idx))
    (g8 : get s 8 = addr (record a (src a idx))) :
    ∃ t, Ready e (if src a idx = dst a idx then 45 else 26) t ∧
      Segment e s t (aliasLog e a idx) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 1 = addr (ticket a idx) ∧
      get t 2 = addr (a.count - idx) ∧
      get t 3 = addr (a.out) ∧
      get t 4 = addr (following a) ∧
      get t 11 = addr (queueField a) ∧
      get t 10 = addr (field a) ∧
      get t 7 = addr (src a idx) ∧
      get t 8 = addr (record a (src a idx)) ∧
      get t 5 = addr (dst a idx) := by
  let s23 := s
  have h23 : Ready e 23 s23 := h
  have b23 : s23.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s24,h24,p23,x23,r23,m23⟩ := readAt ha h23 (by decide) 5 1 8 (by decide) rfl
    (inRead ha h23 (ticketSpan he hi (off:=8) (by decide)).fit (ticketSpan he hi (off:=8) (by decide)).rd)
    (by rw [g1];exact (BitVec.ofNat_add (ticket a idx) 8).symm) (dst a idx) (by rw [b23];exact (read.read (ticketSpan he hi (off:=8) (by decide)).toInput).trans (he.queue idx hi).2)
  have b24 : s24.mem.read8 = s.mem.read8 := by rw [m23]
  obtain ⟨s25,h25,p24,flags24,m24,r24⟩ := compareStep ha h24 (by decide) 7 5 rfl
  have b25 : s25.mem.read8 = s.mem.read8 := by rw [m24];exact b24
  obtain ⟨s26,h26,p25,m25,r25⟩ := branch ha h25 (by decide) (j:=45) .EQ 80
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (src a idx = dst a idx)
    (by rw [flags24,r23 7 (by decide) (by decide),g7,x23];simp only [ConditionHolds,subZ];exact wordEq (srcLt ..) (dstLt ..))
  have b26 : s26.mem.read8 = s.mem.read8 := by rw [m25];exact b25
  exact ⟨_,
    h26,
    ((p23.join p24).join p25),
    b26,
    (by rw [r25 0, r24 0, r23 0 (by decide) (by decide), g0]),
    (by rw [r25 1, r24 1, r23 1 (by decide) (by decide), g1]),
    (by rw [r25 2, r24 2, r23 2 (by decide) (by decide), g2]),
    (by rw [r25 3, r24 3, r23 3 (by decide) (by decide), g3]),
    (by rw [r25 4, r24 4, r23 4 (by decide) (by decide), g4]),
    (by rw [r25 11, r24 11, r23 11 (by decide) (by decide), g11]),
    (by rw [r25 10, r24 10, r23 10 (by decide) (by decide), g10]),
    (by rw [r25 7, r24 7, r23 7 (by decide) (by decide), g7]),
    (by rw [r25 8, r24 8, r23 8 (by decide) (by decide), g8]),
    (by rw [r25 5, r24 5, x23])⟩

end Lantern.Proofs.ARM64.ProcessPendingConsolidations
