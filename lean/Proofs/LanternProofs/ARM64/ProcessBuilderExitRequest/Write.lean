import LanternProofs.ProcessBuilderExitRequest.Access
import LanternProofs.ARM64.ProcessBuilderExitRequest.Extra

namespace Lantern.Proofs.ARM64.ProcessBuilderExitRequest

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.ProcessBuilderExitRequest
open Lantern.Proofs.ProcessBuilderExitRequest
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
variable {pos acc : Nat}

def writeLog (e : Env) (a : Args) (idx : Nat) : List Event := [
    ev e 79 (wr (record a idx+88) 8)]


theorem runWrite (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.write idx))
    (_orig : s.mem.read8 = m)
    (h : Ready e 79 s)
    (g4 : get s 4 = addr (a.out))
    (g5 : get s 5 = addr (record a idx))
    (g8 : get s 8 = addr (deadline a)) :
    ∃ t, Ready e 80 t ∧
      Segment e s t (writeLog e a idx) ∧
      Wrote s.mem.read8 t.mem.read8 (record a idx+88) 8 (deadline a) ∧
      get t 4 = addr (a.out) := by
  let s79 := s
  have h79 : Ready e 79 s79 := h
  have b79 : s79.mem.read8 = s.mem.read8 := rfl
  obtain ⟨hi,small⟩ := hp
  unfold cap at small
  obtain ⟨s80,h80,p79,wr79,r79⟩ := publish ha h79 (by decide)
    (exitSpan he hi).fit (exitSpan he hi).wr 8 5 88 rfl
    (by rw [g5];exact plusAddr _ 88 _ rfl) (v:=deadline a) small (by rw [ite_eq_right (by decide)];exact g8)
  rw [b79] at wr79
  have b80 := wr79
  exact ⟨_,
    h80,
    p79,
    b80,
    (by rw [r79 4, g4])⟩

end Lantern.Proofs.ARM64.ProcessBuilderExitRequest
