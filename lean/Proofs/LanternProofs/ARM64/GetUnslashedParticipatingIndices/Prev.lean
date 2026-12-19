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

def prevLog (e : Env) (a : Args) : List Event := [
    ev e 26 (rd (flagsField a) 8),
    ev e 27]


theorem runPrev (ha : admitted e m a) (he : Entry m a)
    (read : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s.mem.read8)
    (h : Ready e 26 s)
    (g0 : get s 0 = addr (a.state))
    (g2 : get s 2 = addr (a.epoch))
    (g3 : get s 3 = addr (a.bit))
    (g4 : get s 4 = addr (a.out))
    (g5 : get s 5 = addr (a.validators))
    (g9 : get s 9 = addr (field a))
    (g10 : get s 10 = addr (flagsField a)) :
    ∃ t, Ready e 29 t ∧
      Segment e s t (prevLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 2 = addr (a.epoch) ∧
      get t 3 = addr (a.bit) ∧
      get t 4 = addr (a.out) ∧
      get t 5 = addr (a.validators) ∧
      get t 9 = addr (field a) ∧
      get t 10 = addr (flagsField a) ∧
      get t 1 = addr (a.prev) := by
  let s26 := s
  have h26 : Ready e 26 s26 := h
  have b26 : s26.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s27,h27,p26,x26,r26,m26⟩ := readAt ha h26 (by decide) 1 10 0 (by decide) rfl
    (inRead ha h26 (flagsSpan he (off:=0) (by decide) (by decide)).fit (flagsSpan he (off:=0) (by decide) (by decide)).rd)
    (by rw [g10];exact BitVec.add_zero _) (a.prev) (by rw [b26];exact (read.read he (flagsSpan he (off:=0) (by decide) (by decide)).toInput).trans he.prevRef)
  have b27 : s27.mem.read8 = s.mem.read8 := by rw [m26]
  obtain ⟨s28,h28,p27,m27,r27⟩ := back27 ha h27
  have b28 : s28.mem.read8 = s.mem.read8 := by rw [m27];exact b27
  exact ⟨_,
    h28,
    (p26.join p27),
    b28,
    (by rw [r27 0, r26 0 (by decide) (by decide), g0]),
    (by rw [r27 2, r26 2 (by decide) (by decide), g2]),
    (by rw [r27 3, r26 3 (by decide) (by decide), g3]),
    (by rw [r27 4, r26 4 (by decide) (by decide), g4]),
    (by rw [r27 5, r26 5 (by decide) (by decide), g5]),
    (by rw [r27 9, r26 9 (by decide) (by decide), g9]),
    (by rw [r27 10, r26 10 (by decide) (by decide), g10]),
    (by rw [r27 1, x26])⟩

end Lantern.Proofs.ARM64.GetUnslashedParticipatingIndices
