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

def queueLog (e : Env) (_a : Args) (_idx : Nat) (_pos : Nat) (_acc : Nat) : List Event := [
    ev e 50]


theorem runQueue (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.queue idx pos acc))
    (_orig : s.mem.read8 = m)
    (h : Ready e 50 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (a.state+a.start+40*pos))
    (g2 : get s 2 = addr (a.config))
    (g3 : get s 3 = addr (a.count-pos))
    (g4 : get s 4 = addr (a.out))
    (g5 : get s 5 = addr (record a idx))
    (g6 : get s 6 = addr (idx))
    (g7 : get s 7 = addr (acc)) :
    ∃ t, Ready e (if pos = a.count then 60 else 51) t ∧
      Segment e s t (queueLog e a idx pos acc) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 1 = addr (a.state+a.start+40*pos) ∧
      get t 2 = addr (a.config) ∧
      get t 3 = addr (a.count-pos) ∧
      get t 4 = addr (a.out) ∧
      get t 5 = addr (record a idx) ∧
      get t 6 = addr (idx) ∧
      get t 7 = addr (acc) := by
  let s50 := s
  have h50 : Ready e 50 s50 := h
  have b50 : s50.mem.read8 = s.mem.read8 := rfl
  obtain ⟨hi,hj,small⟩ := hp
  unfold cap at small
  obtain ⟨s51,h51,p50,m50,r50⟩ := cbz ha h50 (by decide) (j:=60) 3 (40)
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (pos = a.count)
    (by rw [g3];exact (addrZero (d:=a.count-pos) (by have := bounds he;omega)).trans (by omega))
  have b51 : s51.mem.read8 = s.mem.read8 := by rw [m50]
  exact ⟨_,
    h51,
    p50,
    b51,
    (by rw [r50 0, g0]),
    (by rw [r50 1, g1]),
    (by rw [r50 2, g2]),
    (by rw [r50 3, g3]),
    (by rw [r50 4, g4]),
    (by rw [r50 5, g5]),
    (by rw [r50 6, g6]),
    (by rw [r50 7, g7])⟩

end Lantern.Proofs.ARM64.ProcessBuilderExitRequest
