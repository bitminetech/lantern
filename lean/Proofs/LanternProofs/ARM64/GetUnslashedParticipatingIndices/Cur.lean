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

def curLog (e : Env) (a : Args) : List Event := [
    ev e 28 (rd (flagsField a+16) 8)]


theorem runCur (ha : admitted e m a) (he : Entry m a)
    (read : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s.mem.read8)
    (h : Ready e 28 s)
    (g0 : get s 0 = addr (a.state))
    (g2 : get s 2 = addr (a.epoch))
    (g3 : get s 3 = addr (a.bit))
    (g4 : get s 4 = addr (a.out))
    (g5 : get s 5 = addr (a.validators))
    (g9 : get s 9 = addr (field a))
    (g10 : get s 10 = addr (flagsField a)) :
    ∃ t, Ready e 29 t ∧
      Segment e s t (curLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 2 = addr (a.epoch) ∧
      get t 3 = addr (a.bit) ∧
      get t 4 = addr (a.out) ∧
      get t 5 = addr (a.validators) ∧
      get t 9 = addr (field a) ∧
      get t 10 = addr (flagsField a) ∧
      get t 1 = addr (a.cur) := by
  let s28 := s
  have h28 : Ready e 28 s28 := h
  have b28 : s28.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s29,h29,p28,x28,r28,m28⟩ := readAt ha h28 (by decide) 1 10 16 (by decide) rfl
    (inRead ha h28 (flagsSpan he (off:=16) (by decide) (by decide)).fit (flagsSpan he (off:=16) (by decide) (by decide)).rd)
    (by rw [g10];exact (BitVec.ofNat_add (flagsField a) 16).symm) (a.cur) (by rw [b28];exact (read.read he (flagsSpan he (off:=16) (by decide) (by decide)).toInput).trans he.curRef)
  have b29 : s29.mem.read8 = s.mem.read8 := by rw [m28]
  exact ⟨_,
    h29,
    p28,
    b29,
    (by rw [r28 0 (by decide) (by decide), g0]),
    (by rw [r28 2 (by decide) (by decide), g2]),
    (by rw [r28 3 (by decide) (by decide), g3]),
    (by rw [r28 4 (by decide) (by decide), g4]),
    (by rw [r28 5 (by decide) (by decide), g5]),
    (by rw [r28 9 (by decide) (by decide), g9]),
    (by rw [r28 10 (by decide) (by decide), g10]),
    x28⟩

end Lantern.Proofs.ARM64.GetUnslashedParticipatingIndices
