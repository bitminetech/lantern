import LanternProofs.ParticipationMatching
import LanternProofs.GetUnslashedParticipatingIndices
import LanternProofs.ARM64.GetUnslashedParticipatingIndices.Branches

namespace Lantern.Proofs.ARM64.GetUnslashedParticipatingIndices

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.GetUnslashedParticipatingIndices
open Lantern.Proofs.GetUnslashedParticipatingIndices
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


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {j : Nat}

def finishLog (e : Env) (a : Args) : List Event := [
    ev e 58 (wr (a.out+16) 8)]


theorem runFinish (ha : admitted e m a) (he : Entry m a)
    (room : extent a ≤ a.room)
    (hj : j < 2^64)
    (h : Ready e 58 s)
    (g4 : get s 4 = addr (a.out))
    (g7 : get s 7 = addr (j)) :
    ∃ t, Ready e 59 t ∧
      Segment e s t (finishLog e a) ∧
      Wrote s.mem.read8 t.mem.read8 (a.out+16) 8 (j) := by
  let s58 := s
  have h58 : Ready e 58 s58 := h
  have b58 : s58.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s59,h59,p58,wr58,r58⟩ := publish ha h58 (by decide)
    (outSpan he room (off:=16) (by decide)).fit (outSpan he room (off:=16) (by decide)).wr 7 4 16 rfl
    (by rw [g4];exact (BitVec.ofNat_add (a.out) 16).symm) (v:=j) hj (by rw [ite_eq_right (by decide)];exact g7)
  rw [b58] at wr58
  have b59 := wr58
  exact ⟨_,
    h59,
    p58,
    b59⟩

end Lantern.Proofs.ARM64.GetUnslashedParticipatingIndices
