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
def futureLog (e : Env) (a : Args) (idx : Nat) : List Event := [
    ev e 20 (rd (record a (src a idx)+120) 8),
    ev e 21,
    ev e 22]


theorem runFuture (ha : admitted e m a) (he : Entry m a)
    (read : Progress m a s.mem.read8 xs)
    (hi : idx < a.count)
    (h : Ready e 20 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (ticket a idx))
    (g2 : get s 2 = addr (a.count - idx))
    (g3 : get s 3 = addr (a.out))
    (g4 : get s 4 = addr (following a))
    (g11 : get s 11 = addr (queueField a))
    (g10 : get s 10 = addr (field a))
    (g7 : get s 7 = addr (src a idx))
    (g8 : get s 8 = addr (record a (src a idx))) :
    ∃ t, Ready e (if following a < withdraw a idx then 48 else 23) t ∧
      Segment e s t (futureLog e a idx) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 1 = addr (ticket a idx) ∧
      get t 2 = addr (a.count - idx) ∧
      get t 3 = addr (a.out) ∧
      get t 4 = addr (following a) ∧
      get t 11 = addr (queueField a) ∧
      get t 10 = addr (field a) ∧
      get t 7 = addr (src a idx) ∧
      get t 8 = addr (record a (src a idx)) := by
  let s20 := s
  have h20 : Ready e 20 s20 := h
  have b20 : s20.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s21,h21,p20,x20,r20,m20⟩ := readAt ha h20 (by decide) 6 8 120 (by decide) rfl
    (inRead ha h20 (itemAligned he hi (off:=120) (by decide) (by decide)).fit (itemAligned he hi (off:=120) (by decide) (by decide)).rd)
    (by rw [g8];exact (BitVec.ofNat_add (record a (src a idx)) 120).symm) (withdraw a idx) (by rw [b20];exact (read.read (itemAligned he hi (off:=120) (by decide) (by decide)).toInput).trans (rows he hi).2.1)
  have b21 : s21.mem.read8 = s.mem.read8 := by rw [m20]
  obtain ⟨s22,h22,p21,flags21,m21,r21⟩ := compareStep ha h21 (by decide) 4 6 rfl
  have b22 : s22.mem.read8 = s.mem.read8 := by rw [m21];exact b21
  obtain ⟨s23,h23,p22,m22,r22⟩ := branch ha h22 (by decide) (j:=48) .CC 104
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (following a < withdraw a idx)
    (by rw [flags21,subZero,r20 4 (by decide) (by decide),g4,x20,addrVal (followingLt a),addrVal (withdrawLt ..)])
  have b23 : s23.mem.read8 = s.mem.read8 := by rw [m22];exact b22
  exact ⟨_,
    h23,
    ((p20.join p21).join p22),
    b23,
    (by rw [r22 0, r21 0, r20 0 (by decide) (by decide), g0]),
    (by rw [r22 1, r21 1, r20 1 (by decide) (by decide), g1]),
    (by rw [r22 2, r21 2, r20 2 (by decide) (by decide), g2]),
    (by rw [r22 3, r21 3, r20 3 (by decide) (by decide), g3]),
    (by rw [r22 4, r21 4, r20 4 (by decide) (by decide), g4]),
    (by rw [r22 11, r21 11, r20 11 (by decide) (by decide), g11]),
    (by rw [r22 10, r21 10, r20 10 (by decide) (by decide), g10]),
    (by rw [r22 7, r21 7, r20 7 (by decide) (by decide), g7]),
    (by rw [r22 8, r21 8, r20 8 (by decide) (by decide), g8])⟩

end Lantern.Proofs.ARM64.ProcessPendingConsolidations
