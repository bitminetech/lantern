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

def slashedLog (e : Env) (a : Args) (idx : Nat) : List Event := [
    ev e 44 (rd (source a idx+88) 1),
    ev e 45]


theorem runSlashed (ha : admitted e m a) (he : Entry m a)
    (read : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s.mem.read8)
    (hi : idx < a.validators)
    (h : Ready e 44 s)
    (g0 : get s 0 = addr (source a idx))
    (g1 : get s 1 = addr (atFlag a idx))
    (g2 : get s 2 = addr (a.epoch))
    (g3 : get s 3 = addr (a.bit))
    (g4 : get s 4 = addr (a.out))
    (g5 : get s 5 = addr (a.validators))
    (g6 : get s 6 = addr (idx))
    (g7 : get s 7 = addr (j)) :
    ∃ t, Ready e (if slashed m a idx ≠ 0 then 54 else 46) t ∧
      Segment e s t (slashedLog e a idx) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (source a idx) ∧
      get t 1 = addr (atFlag a idx) ∧
      get t 2 = addr (a.epoch) ∧
      get t 3 = addr (a.bit) ∧
      get t 4 = addr (a.out) ∧
      get t 5 = addr (a.validators) ∧
      get t 6 = addr (idx) ∧
      get t 7 = addr (j) := by
  let s44 := s
  have h44 : Ready e 44 s44 := h
  have b44 : s44.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s45,h45,p44,x44,r44,m44⟩ := readOne ha h44 (by decide) 8 0 88 (by decide) rfl
    (itemSpan he hi (off:=88) (n:=1) (by decide)).fit (itemSpan he hi (off:=88) (n:=1) (by decide)).rd
    (by rw [g0];exact (BitVec.ofNat_add (source a idx) 88).symm) (slashed m a idx) (by rw [b44];exact (read.read he (itemSpan he hi (off:=88) (n:=1) (by decide))).trans (byteEq _ _))
  have b45 : s45.mem.read8 = s.mem.read8 := by rw [m44]
  obtain ⟨s46,h46,p45,m45,r45⟩ := cbnz ha h45 (by decide) (j:=54) 8 36
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (slashed m a idx ≠ 0)
    (by rw [x44];exact not_congr (addrZero (byteLt m (source a idx+88))))
  have b46 : s46.mem.read8 = s.mem.read8 := by rw [m45];exact b45
  exact ⟨_,
    h46,
    (p44.join p45),
    b46,
    (by rw [r45 0, r44 0 (by decide) (by decide), g0]),
    (by rw [r45 1, r44 1 (by decide) (by decide), g1]),
    (by rw [r45 2, r44 2 (by decide) (by decide), g2]),
    (by rw [r45 3, r44 3 (by decide) (by decide), g3]),
    (by rw [r45 4, r44 4 (by decide) (by decide), g4]),
    (by rw [r45 5, r44 5 (by decide) (by decide), g5]),
    (by rw [r45 6, r44 6 (by decide) (by decide), g6]),
    (by rw [r45 7, r44 7 (by decide) (by decide), g7])⟩

end Lantern.Proofs.ARM64.GetUnslashedParticipatingIndices
