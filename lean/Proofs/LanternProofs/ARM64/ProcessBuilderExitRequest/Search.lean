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

def searchLog (e : Env) (_a : Args) (_idx : Nat) : List Event := [
    ev e 7]


theorem runSearch (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.search idx))
    (_orig : s.mem.read8 = m)
    (h : Ready e 7 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (a.request))
    (g2 : get s 2 = addr (a.config))
    (g3 : get s 3 = addr (a.size - idx))
    (g4 : get s 4 = addr (a.out))
    (g5 : get s 5 = addr (record a idx))
    (g6 : get s 6 = addr (idx)) :
    ∃ t, Ready e (if idx = a.size then 80 else 8) t ∧
      Segment e s t (searchLog e a idx) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 1 = addr (a.request) ∧
      get t 2 = addr (a.config) ∧
      get t 3 = addr (a.size - idx) ∧
      get t 4 = addr (a.out) ∧
      get t 5 = addr (record a idx) ∧
      get t 6 = addr (idx) := by
  let s7 := s
  have h7 : Ready e 7 s7 := h
  have b7 : s7.mem.read8 = s.mem.read8 := rfl
  have hi : idx ≤ a.size := hp
  obtain ⟨s8,h8,p7,m7,r7⟩ := cbz ha h7 (by decide) (j:=80) 3 (292)
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (idx = a.size)
    (by rw [g3];exact (addrZero (d:=a.size - idx) (by have := bounds he;omega)).trans (by omega))
  have b8 : s8.mem.read8 = s.mem.read8 := by rw [m7]
  exact ⟨_,
    h8,
    p7,
    b8,
    (by rw [r7 0, g0]),
    (by rw [r7 1, g1]),
    (by rw [r7 2, g2]),
    (by rw [r7 3, g3]),
    (by rw [r7 4, g4]),
    (by rw [r7 5, g5]),
    (by rw [r7 6, g6])⟩

end Lantern.Proofs.ARM64.ProcessBuilderExitRequest
