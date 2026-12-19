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
def hitLog (e : Env) (a : Args) (idx : Nat) : List Event := [
    ev e 47 (rd (dest a idx) 8),
    ev e 48]


theorem runHit (ha : admitted e m a) (he : Entry m a)
    (read : Progress m a s.mem.read8 idx)
    (hi : idx < a.validators)
    (h : Ready e 47 s)
    (g0 : get s 0 = addr (source a idx))
    (g1 : get s 1 = addr (biasPtr a))
    (g2 : get s 2 = addr (recovery a))
    (g3 : get s 3 = addr (a.out))
    (g4 : get s 4 = addr (current a))
    (g5 : get s 5 = addr (atFlag a idx))
    (g6 : get s 6 = addr (dest a idx))
    (g7 : get s 7 = addr (a.validators - idx)) :
    ∃ t, Ready e (if (a.scores idx).toNat = 0 then 63 else 49) t ∧
      Segment e s t (hitLog e a idx) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (source a idx) ∧
      get t 1 = addr (biasPtr a) ∧
      get t 2 = addr (recovery a) ∧
      get t 3 = addr (a.out) ∧
      get t 4 = addr (current a) ∧
      get t 5 = addr (atFlag a idx) ∧
      get t 6 = addr (dest a idx) ∧
      get t 7 = addr (a.validators - idx) ∧
      get t 8 = addr ((a.scores idx).toNat) := by
  let s47 := s
  have h47 : Ready e 47 s47 := h
  have b47 : s47.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s48,h48,p47,x47,r47,m47⟩ := readAt ha h47 (by decide) 8 6 0 (by decide) rfl
    (inRead ha h47 (destSpan he hi).fit (destSpan he hi).rd)
    (by rw [g6];exact BitVec.add_zero _) ((a.scores idx).toNat) (by rw [b47];exact read.score hi)
  have b48 : s48.mem.read8 = s.mem.read8 := by rw [m47]
  obtain ⟨s49,h49,p48,m48,r48⟩ := cbz ha h48 (by decide) (j:=63) 8 60
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl ((a.scores idx).toNat = 0)
    (by rw [x47];exact addrZero (a.scores idx).toNat_lt)
  have b49 : s49.mem.read8 = s.mem.read8 := by rw [m48];exact b48
  exact ⟨_,
    h49,
    (p47.join p48),
    b49,
    (by rw [r48 0, r47 0 (by decide) (by decide), g0]),
    (by rw [r48 1, r47 1 (by decide) (by decide), g1]),
    (by rw [r48 2, r47 2 (by decide) (by decide), g2]),
    (by rw [r48 3, r47 3 (by decide) (by decide), g3]),
    (by rw [r48 4, r47 4 (by decide) (by decide), g4]),
    (by rw [r48 5, r47 5 (by decide) (by decide), g5]),
    (by rw [r48 6, r47 6 (by decide) (by decide), g6]),
    (by rw [r48 7, r47 7 (by decide) (by decide), g7]),
    (by rw [r48 8, x47])⟩

end Lantern.Proofs.ARM64.ProcessInactivityUpdates
