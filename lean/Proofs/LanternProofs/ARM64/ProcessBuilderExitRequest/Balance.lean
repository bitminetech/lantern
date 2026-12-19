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

def balanceLog (e : Env) (_a : Args) (_idx : Nat) (_acc : Nat) : List Event := [
    ev e 73]


theorem runBalance (ha : admitted e m a) (_he : Entry m a)
    (hp : permitted a (.balance idx acc))
    (_orig : s.mem.read8 = m)
    (h : Ready e 73 s)
    (g0 : get s 0 = addr (a.state))
    (g2 : get s 2 = addr (a.config))
    (g4 : get s 4 = addr (a.out))
    (g5 : get s 5 = addr (record a idx))
    (g7 : get s 7 = addr (acc)) :
    ∃ t, Ready e (if acc ≠ 0 then 80 else 74) t ∧
      Segment e s t (balanceLog e a idx acc) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 2 = addr (a.config) ∧
      get t 4 = addr (a.out) ∧
      get t 5 = addr (record a idx) := by
  let s73 := s
  have h73 : Ready e 73 s73 := h
  have b73 : s73.mem.read8 = s.mem.read8 := rfl
  obtain ⟨hi,small⟩ := hp
  unfold cap at small
  obtain ⟨s74,h74,p73,m73,r73⟩ := cbnz ha h73 (by decide) (j:=80) 7 (28)
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (acc ≠ 0)
    (by rw [g7];exact not_congr (addrZero small))
  have b74 : s74.mem.read8 = s.mem.read8 := by rw [m73]
  exact ⟨_,
    h74,
    p73,
    b74,
    (by rw [r73 0, g0]),
    (by rw [r73 2, g2]),
    (by rw [r73 4, g4]),
    (by rw [r73 5, g5])⟩

end Lantern.Proofs.ARM64.ProcessBuilderExitRequest
