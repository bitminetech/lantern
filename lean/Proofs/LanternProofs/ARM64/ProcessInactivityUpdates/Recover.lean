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
def recoverLog (e : Env) (_a : Args) : List Event := [
    ev e 64,
    ev e 65]


theorem runRecover (ha : admitted e m a) (_he : Entry m a)
    (small : n < 2^64)
    (h : Ready e 64 s)
    (g0 : get s 0 = addr (source a idx))
    (g1 : get s 1 = addr (biasPtr a))
    (g2 : get s 2 = addr (recovery a))
    (g3 : get s 3 = addr (a.out))
    (g4 : get s 4 = addr (current a))
    (g5 : get s 5 = addr (atFlag a idx))
    (g6 : get s 6 = addr (dest a idx))
    (g7 : get s 7 = addr (a.validators - idx))
    (g8 : get s 8 = addr (n)) :
    ∃ t, Ready e (if recovery a ≤ n then 68 else 66) t ∧
      Segment e s t (recoverLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (source a idx) ∧
      get t 1 = addr (biasPtr a) ∧
      get t 2 = addr (recovery a) ∧
      get t 3 = addr (a.out) ∧
      get t 4 = addr (current a) ∧
      get t 5 = addr (atFlag a idx) ∧
      get t 6 = addr (dest a idx) ∧
      get t 7 = addr (a.validators - idx) ∧
      get t 8 = addr (n) := by
  let s64 := s
  have h64 : Ready e 64 s64 := h
  have b64 : s64.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s65,h65,p64,flags64,m64,r64⟩ := compareStep ha h64 (by decide) 8 2 rfl
  have b65 : s65.mem.read8 = s.mem.read8 := by rw [m64]
  obtain ⟨s66,h66,p65,m65,r65⟩ := branch ha h65 (by decide) (j:=68) .CS 12
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (recovery a ≤ n)
    (by rw [flags64];simp only [ConditionHolds,subC,Bool.not_eq_true,decide_eq_true_eq,decide_eq_false_iff_not,Nat.not_le];rw [g8,g2,addrVal small,addrVal (recoveryLt a)])
  have b66 : s66.mem.read8 = s.mem.read8 := by rw [m65];exact b65
  exact ⟨_,
    h66,
    (p64.join p65),
    b66,
    (by rw [r65 0, r64 0, g0]),
    (by rw [r65 1, r64 1, g1]),
    (by rw [r65 2, r64 2, g2]),
    (by rw [r65 3, r64 3, g3]),
    (by rw [r65 4, r64 4, g4]),
    (by rw [r65 5, r64 5, g5]),
    (by rw [r65 6, r64 6, g6]),
    (by rw [r65 7, r64 7, g7]),
    (by rw [r65 8, r64 8, g8])⟩

end Lantern.Proofs.ARM64.ProcessInactivityUpdates
