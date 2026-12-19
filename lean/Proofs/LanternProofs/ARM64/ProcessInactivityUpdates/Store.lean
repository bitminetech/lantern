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
def storeLog (e : Env) (a : Args) (idx : Nat) : List Event := [
    ev e 69 (wr (dest a idx) 8)]


theorem runStore (ha : admitted e m a) (he : Entry m a)
    (hi : idx < a.validators)
    (small : updated a idx < 2^64)
    (h : Ready e 69 s)
    (g0 : get s 0 = addr (source a idx))
    (g1 : get s 1 = addr (biasPtr a))
    (g2 : get s 2 = addr (recovery a))
    (g3 : get s 3 = addr (a.out))
    (g4 : get s 4 = addr (current a))
    (g5 : get s 5 = addr (atFlag a idx))
    (g6 : get s 6 = addr (dest a idx))
    (g7 : get s 7 = addr (a.validators - idx))
    (g8 : get s 8 = addr (updated a idx)) :
    ∃ t, Ready e 70 t ∧
      Segment e s t (storeLog e a idx) ∧
      Wrote s.mem.read8 t.mem.read8 (dest a idx) 8 (updated a idx) ∧
      get t 0 = addr (source a idx) ∧
      get t 1 = addr (biasPtr a) ∧
      get t 2 = addr (recovery a) ∧
      get t 3 = addr (a.out) ∧
      get t 4 = addr (current a) ∧
      get t 5 = addr (atFlag a idx) ∧
      get t 6 = addr (dest a idx) ∧
      get t 7 = addr (a.validators - idx) := by
  let s69 := s
  have h69 : Ready e 69 s69 := h
  have b69 : s69.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s70,h70,p69,wr69,r69⟩ := publish ha h69 (by decide)
    (destSpan he hi).fit (destSpan he hi).wr 8 6 0 rfl
    (by rw [g6];exact BitVec.add_zero _) (v:=updated a idx) small (by rw [ite_eq_right (by decide)];exact g8)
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
    (by rw [r69 7, g7])⟩

end Lantern.Proofs.ARM64.ProcessInactivityUpdates
