import LanternProofs.InactivityArithmetic
import LanternProofs.InactivityFold
import LanternProofs.ARM64.ProcessInactivityUpdates.Branches

namespace Lantern.Proofs.ARM64.ProcessInactivityUpdates

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.ProcessInactivityUpdates
open Lantern.Proofs.ProcessInactivityUpdates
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
open EthLib.Consensus (hasFlag)
def exitcheckLog (e : Env) (a : Args) (idx : Nat) : List Event := [
    ev e 39 (rd (source a idx+112) 8),
    ev e 40,
    ev e 41]


theorem runExitCheck (ha : admitted e m a) (he : Entry m a)
    (read : Progress m a s.mem.read8 idx)
    (hi : idx < a.validators)
    (h : Ready e 39 s)
    (g0 : get s 0 = addr (source a idx))
    (g1 : get s 1 = addr (biasPtr a))
    (g2 : get s 2 = addr (recovery a))
    (g3 : get s 3 = addr (a.out))
    (g4 : get s 4 = addr (current a))
    (g5 : get s 5 = addr (atFlag a idx))
    (g6 : get s 6 = addr (dest a idx))
    (g7 : get s 7 = addr (a.validators - idx)) :
    ∃ t, Ready e (if exitAt a idx < current a then 51 else 42) t ∧
      Segment e s t (exitcheckLog e a idx) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (source a idx) ∧
      get t 1 = addr (biasPtr a) ∧
      get t 2 = addr (recovery a) ∧
      get t 3 = addr (a.out) ∧
      get t 4 = addr (current a) ∧
      get t 5 = addr (atFlag a idx) ∧
      get t 6 = addr (dest a idx) ∧
      get t 7 = addr (a.validators - idx) := by
  let s39 := s
  have h39 : Ready e 39 s39 := h
  have b39 : s39.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s40,h40,p39,x39,r39,m39⟩ := readAt ha h39 (by decide) 8 0 112 (by decide) rfl
    (inRead ha h39 (itemAligned he hi (off:=112) (by decide) (by decide)).fit (itemAligned he hi (off:=112) (by decide) (by decide)).rd)
    (by rw [g0];exact (BitVec.ofNat_add (source a idx) 112).symm) (exitAt a idx) (by rw [b39];exact (read.read (Nat.le_of_lt hi) (itemAligned he hi (off:=112) (by decide) (by decide)).toInput).trans (rowValues he hi).2.1)
  have b40 : s40.mem.read8 = s.mem.read8 := by rw [m39]
  obtain ⟨s41,h41,p40,flags40,m40,r40⟩ := compareStep ha h40 (by decide) 8 4 rfl
  have b41 : s41.mem.read8 = s.mem.read8 := by rw [m40];exact b40
  obtain ⟨s42,h42,p41,m41,r41⟩ := branch ha h41 (by decide) (j:=51) .CC 40
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (exitAt a idx < current a)
    (by rw [flags40,subZero,x39,r39 4 (by decide) (by decide),g4,addrVal (show exitAt a idx < 2^64 by rw [← (rowValues he hi).2.1];exact GetIndexForNewBuilder.u64At_lt _ _),addrVal (currentLt a)])
  have b42 : s42.mem.read8 = s.mem.read8 := by rw [m41];exact b41
  exact ⟨_,
    h42,
    ((p39.join p40).join p41),
    b42,
    (by rw [r41 0, r40 0, r39 0 (by decide) (by decide), g0]),
    (by rw [r41 1, r40 1, r39 1 (by decide) (by decide), g1]),
    (by rw [r41 2, r40 2, r39 2 (by decide) (by decide), g2]),
    (by rw [r41 3, r40 3, r39 3 (by decide) (by decide), g3]),
    (by rw [r41 4, r40 4, r39 4 (by decide) (by decide), g4]),
    (by rw [r41 5, r40 5, r39 5 (by decide) (by decide), g5]),
    (by rw [r41 6, r40 6, r39 6 (by decide) (by decide), g6]),
    (by rw [r41 7, r40 7, r39 7 (by decide) (by decide), g7])⟩

end Lantern.Proofs.ARM64.ProcessInactivityUpdates
