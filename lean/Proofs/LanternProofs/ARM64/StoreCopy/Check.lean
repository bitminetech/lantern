import LanternProofs.StoreResizeArithmetic
import LanternProofs.ARM64.StoreCopy.CpuLemmas

namespace Lantern.Proofs.ARM64.StoreCopy

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.StoreCopy
open Lantern.Proofs.StoreCopy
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

open Lantern.ARM64.ForkDataRoot (Stable platform field store)
open Lantern.Reference.ForkDataRoot (Wrote)
open Lantern.ARM64



variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.StoreSize (nodeStride)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {j : Nat}
def checkLog (e : Env) (_a : Args) : List Event := [
    ev e 92]


theorem runCheck (ha : admitted e m a) (he : Entry m a)
    (en : sufficient a)
    (h : Ready e 92 s)
    (g5 : get s 5 = addr (a.validators-a.count))
    (g7 : get s 7 = addr (cell a a.count)) :
    ∃ t, Ready e (if a.count = a.validators then 101 else 93) t ∧
      Segment e s t (checkLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 5 = addr (a.validators-a.count) ∧
      get t 7 = addr (cell a a.count) := by
  let s92 := s
  have h92 : Ready e 92 s92 := h
  have b92 : s92.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s93,h93,p92,m92,r92⟩ := cbz ha h92 (by decide) (j:=101) 5 (36)
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (a.count = a.validators)
    (by rw [g5];exact more he en)
  have b93 : s93.mem.read8 = s.mem.read8 := by rw [m92]
  exact ⟨_,
    h93,
    p92,
    b93,
    (by rw [r92 5, g5]),
    (by rw [r92 7, g7])⟩

end Lantern.Proofs.ARM64.StoreCopy
