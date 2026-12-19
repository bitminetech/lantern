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

def hitLog (e : Env) (_a : Args) (_idx : Nat) : List Event := [
    ev e 18]


theorem runHit (ha : admitted e m a) (_he : Entry m a)
    (hp : permitted a (.hit idx))
    (_orig : s.mem.read8 = m)
    (h : Ready e 18 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (a.request))
    (g2 : get s 2 = addr (a.config))
    (_g3 : get s 3 = addr (a.size - idx))
    (g4 : get s 4 = addr (a.out))
    (g5 : get s 5 = addr (record a idx))
    (g6 : get s 6 = addr (idx)) :
    ∃ t, Ready e 23 t ∧
      Segment e s t (hitLog e a idx) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 1 = addr (a.request) ∧
      get t 2 = addr (a.config) ∧
      get t 4 = addr (a.out) ∧
      get t 5 = addr (record a idx) ∧
      get t 6 = addr (idx) := by
  let s18 := s
  have h18 : Ready e 18 s18 := h
  have b18 : s18.mem.read8 = s.mem.read8 := rfl
  have hi : idx < a.size := hp
  obtain ⟨s19,h19,p18,m18,r18⟩ := back18 ha h18
  have b19 : s19.mem.read8 = s.mem.read8 := by rw [m18]
  exact ⟨_,
    h19,
    p18,
    b19,
    (by rw [r18 0, g0]),
    (by rw [r18 1, g1]),
    (by rw [r18 2, g2]),
    (by rw [r18 4, g4]),
    (by rw [r18 5, g5]),
    (by rw [r18 6, g6])⟩

end Lantern.Proofs.ARM64.ProcessBuilderExitRequest
