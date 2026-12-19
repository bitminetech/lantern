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
def slashedLog (e : Env) (a : Args) (idx : Nat) : List Event := [
    ev e 42 (rd (source a idx+88) 1),
    ev e 43]


theorem runSlashed (ha : admitted e m a) (he : Entry m a)
    (read : Progress m a s.mem.read8 idx)
    (hi : idx < a.validators)
    (h : Ready e 42 s)
    (g0 : get s 0 = addr (source a idx))
    (g1 : get s 1 = addr (biasPtr a))
    (g2 : get s 2 = addr (recovery a))
    (g3 : get s 3 = addr (a.out))
    (g4 : get s 4 = addr (current a))
    (g5 : get s 5 = addr (atFlag a idx))
    (g6 : get s 6 = addr (dest a idx))
    (g7 : get s 7 = addr (a.validators - idx)) :
    ∃ t, Ready e (if slashed a idx = true then 56 else 44) t ∧
      Segment e s t (slashedLog e a idx) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (source a idx) ∧
      get t 1 = addr (biasPtr a) ∧
      get t 2 = addr (recovery a) ∧
      get t 3 = addr (a.out) ∧
      get t 4 = addr (current a) ∧
      get t 5 = addr (atFlag a idx) ∧
      get t 6 = addr (dest a idx) ∧
      get t 7 = addr (a.validators - idx) := by
  let s42 := s
  have h42 : Ready e 42 s42 := h
  have b42 : s42.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s43,h43,p42,x42,r42,m42⟩ := readOne ha h42 (by decide) 8 0 88 (by decide) rfl
    (itemSpan he hi (off:=88) (n:=1) (by decide)).fit (itemSpan he hi (off:=88) (n:=1) (by decide)).rd
    (by rw [g0];exact (BitVec.ofNat_add (source a idx) 88).symm) (u8At m (source a idx+88)) (by rw [b42];exact (read.read (Nat.le_of_lt hi) (itemSpan he hi (off:=88) (n:=1) (by decide))).trans (byteEq _ _))
  have b43 : s43.mem.read8 = s.mem.read8 := by rw [m42]
  obtain ⟨s44,h44,p43,m43,r43⟩ := cbnz ha h43 (by decide) (j:=56) 8 52
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (slashed a idx = true)
    (by rw [x42];exact rowNonzero he hi)
  have b44 : s44.mem.read8 = s.mem.read8 := by rw [m43];exact b43
  exact ⟨_,
    h44,
    (p42.join p43),
    b44,
    (by rw [r43 0, r42 0 (by decide) (by decide), g0]),
    (by rw [r43 1, r42 1 (by decide) (by decide), g1]),
    (by rw [r43 2, r42 2 (by decide) (by decide), g2]),
    (by rw [r43 3, r42 3 (by decide) (by decide), g3]),
    (by rw [r43 4, r42 4 (by decide) (by decide), g4]),
    (by rw [r43 5, r42 5 (by decide) (by decide), g5]),
    (by rw [r43 6, r42 6 (by decide) (by decide), g6]),
    (by rw [r43 7, r42 7 (by decide) (by decide), g7])⟩

end Lantern.Proofs.ARM64.ProcessInactivityUpdates
