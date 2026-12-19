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

def zeroLog (e : Env) (_a : Args) : List Event := [
    ev e 22]


theorem runZero (ha : admitted e m a) (he : Entry m a)
    (h : Ready e 22 s)
    (g0 : get s 0 = addr (a.state))
    (g2 : get s 2 = addr (a.epoch))
    (g3 : get s 3 = addr (a.bit))
    (g4 : get s 4 = addr (a.out))
    (g5 : get s 5 = addr (a.validators))
    (g9 : get s 9 = addr (field a))
    (g10 : get s 10 = addr (flagsField a))
    (g8 : get s 8 = addr (current a)) :
    ∃ t, Ready e (if current a = 0 then 63 else 23) t ∧
      Segment e s t (zeroLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 2 = addr (a.epoch) ∧
      get t 3 = addr (a.bit) ∧
      get t 4 = addr (a.out) ∧
      get t 5 = addr (a.validators) ∧
      get t 9 = addr (field a) ∧
      get t 10 = addr (flagsField a) ∧
      get t 8 = addr (current a) := by
  let s22 := s
  have h22 : Ready e 22 s22 := h
  have b22 : s22.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s23,h23,p22,m22,r22⟩ := cbz ha h22 (by decide) (j:=63) 8 164
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (current a = 0)
    (by rw [g8];exact addrZero (currentLt he))
  have b23 : s23.mem.read8 = s.mem.read8 := by rw [m22]
  exact ⟨_,
    h23,
    p22,
    b23,
    (by rw [r22 0, g0]),
    (by rw [r22 2, g2]),
    (by rw [r22 3, g3]),
    (by rw [r22 4, g4]),
    (by rw [r22 5, g5]),
    (by rw [r22 9, g9]),
    (by rw [r22 10, g10]),
    (by rw [r22 8, g8])⟩

end Lantern.Proofs.ARM64.GetUnslashedParticipatingIndices
