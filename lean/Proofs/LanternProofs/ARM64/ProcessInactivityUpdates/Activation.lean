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
def activationLog (e : Env) (a : Args) (idx : Nat) : List Event := [
    ev e 36 (rd (source a idx+104) 8),
    ev e 37,
    ev e 38]


theorem runActivation (ha : admitted e m a) (he : Entry m a)
    (read : Progress m a s.mem.read8 idx)
    (hi : idx < a.validators)
    (h : Ready e 36 s)
    (g0 : get s 0 = addr (source a idx))
    (g1 : get s 1 = addr (biasPtr a))
    (g2 : get s 2 = addr (recovery a))
    (g3 : get s 3 = addr (a.out))
    (g4 : get s 4 = addr (current a))
    (g5 : get s 5 = addr (atFlag a idx))
    (g6 : get s 6 = addr (dest a idx))
    (g7 : get s 7 = addr (a.validators - idx)) :
    ∃ t, Ready e (if current a ≤ activation a idx then 51 else 39) t ∧
      Segment e s t (activationLog e a idx) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (source a idx) ∧
      get t 1 = addr (biasPtr a) ∧
      get t 2 = addr (recovery a) ∧
      get t 3 = addr (a.out) ∧
      get t 4 = addr (current a) ∧
      get t 5 = addr (atFlag a idx) ∧
      get t 6 = addr (dest a idx) ∧
      get t 7 = addr (a.validators - idx) := by
  let s36 := s
  have h36 : Ready e 36 s36 := h
  have b36 : s36.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s37,h37,p36,x36,r36,m36⟩ := readAt ha h36 (by decide) 8 0 104 (by decide) rfl
    (inRead ha h36 (itemAligned he hi (off:=104) (by decide) (by decide)).fit (itemAligned he hi (off:=104) (by decide) (by decide)).rd)
    (by rw [g0];exact (BitVec.ofNat_add (source a idx) 104).symm) (activation a idx) (by rw [b36];exact (read.read (Nat.le_of_lt hi) (itemAligned he hi (off:=104) (by decide) (by decide)).toInput).trans (rowValues he hi).1)
  have b37 : s37.mem.read8 = s.mem.read8 := by rw [m36]
  obtain ⟨s38,h38,p37,flags37,m37,r37⟩ := compareStep ha h37 (by decide) 8 4 rfl
  have b38 : s38.mem.read8 = s.mem.read8 := by rw [m37];exact b37
  obtain ⟨s39,h39,p38,m38,r38⟩ := branch ha h38 (by decide) (j:=51) .CS 52
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (current a ≤ activation a idx)
    (by rw [flags37];simp only [ConditionHolds,subC,Bool.not_eq_true,decide_eq_true_eq,decide_eq_false_iff_not,Nat.not_le];rw [x36,r36 4 (by decide) (by decide),g4,addrVal (show activation a idx < 2^64 by rw [← (rowValues he hi).1];exact GetIndexForNewBuilder.u64At_lt _ _),addrVal (currentLt a)])
  have b39 : s39.mem.read8 = s.mem.read8 := by rw [m38];exact b38
  exact ⟨_,
    h39,
    ((p36.join p37).join p38),
    b39,
    (by rw [r38 0, r37 0, r36 0 (by decide) (by decide), g0]),
    (by rw [r38 1, r37 1, r36 1 (by decide) (by decide), g1]),
    (by rw [r38 2, r37 2, r36 2 (by decide) (by decide), g2]),
    (by rw [r38 3, r37 3, r36 3 (by decide) (by decide), g3]),
    (by rw [r38 4, r37 4, r36 4 (by decide) (by decide), g4]),
    (by rw [r38 5, r37 5, r36 5 (by decide) (by decide), g5]),
    (by rw [r38 6, r37 6, r36 6 (by decide) (by decide), g6]),
    (by rw [r38 7, r37 7, r36 7 (by decide) (by decide), g7])⟩

end Lantern.Proofs.ARM64.ProcessInactivityUpdates
