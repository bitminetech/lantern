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
def inactiveLog (e : Env) (a : Args) (idx : Nat) : List Event := [
    ev e 51 (rd (source a idx+88) 1),
    ev e 52]


theorem runInactive (ha : admitted e m a) (he : Entry m a)
    (read : Progress m a s.mem.read8 idx)
    (hi : idx < a.validators)
    (h : Ready e 51 s)
    (g0 : get s 0 = addr (source a idx))
    (g1 : get s 1 = addr (biasPtr a))
    (g2 : get s 2 = addr (recovery a))
    (g3 : get s 3 = addr (a.out))
    (g4 : get s 4 = addr (current a))
    (g5 : get s 5 = addr (atFlag a idx))
    (g6 : get s 6 = addr (dest a idx))
    (g7 : get s 7 = addr (a.validators - idx)) :
    ∃ t, Ready e (if slashed a idx = false then 70 else 53) t ∧
      Segment e s t (inactiveLog e a idx) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (source a idx) ∧
      get t 1 = addr (biasPtr a) ∧
      get t 2 = addr (recovery a) ∧
      get t 3 = addr (a.out) ∧
      get t 4 = addr (current a) ∧
      get t 5 = addr (atFlag a idx) ∧
      get t 6 = addr (dest a idx) ∧
      get t 7 = addr (a.validators - idx) := by
  let s51 := s
  have h51 : Ready e 51 s51 := h
  have b51 : s51.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s52,h52,p51,x51,r51,m51⟩ := readOne ha h51 (by decide) 8 0 88 (by decide) rfl
    (itemSpan he hi (off:=88) (n:=1) (by decide)).fit (itemSpan he hi (off:=88) (n:=1) (by decide)).rd
    (by rw [g0];exact (BitVec.ofNat_add (source a idx) 88).symm) (u8At m (source a idx+88)) (by rw [b51];exact (read.read (Nat.le_of_lt hi) (itemSpan he hi (off:=88) (n:=1) (by decide))).trans (byteEq _ _))
  have b52 : s52.mem.read8 = s.mem.read8 := by rw [m51]
  obtain ⟨s53,h53,p52,m52,r52⟩ := cbz ha h52 (by decide) (j:=70) 8 72
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (slashed a idx = false)
    (by rw [x51];exact rowZero he hi)
  have b53 : s53.mem.read8 = s.mem.read8 := by rw [m52];exact b52
  exact ⟨_,
    h53,
    (p51.join p52),
    b53,
    (by rw [r52 0, r51 0 (by decide) (by decide), g0]),
    (by rw [r52 1, r51 1 (by decide) (by decide), g1]),
    (by rw [r52 2, r51 2 (by decide) (by decide), g2]),
    (by rw [r52 3, r51 3 (by decide) (by decide), g3]),
    (by rw [r52 4, r51 4 (by decide) (by decide), g4]),
    (by rw [r52 5, r51 5 (by decide) (by decide), g5]),
    (by rw [r52 6, r51 6 (by decide) (by decide), g6]),
    (by rw [r52 7, r51 7 (by decide) (by decide), g7])⟩

end Lantern.Proofs.ARM64.ProcessInactivityUpdates
