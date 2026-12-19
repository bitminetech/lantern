import LanternProofs.ConsolidationsArithmetic
import LanternProofs.ConsolidationsFold
import LanternProofs.ARM64.ProcessPendingConsolidations.Branches

namespace Lantern.Proofs.ARM64.ProcessPendingConsolidations

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.ProcessPendingConsolidations
open Lantern.Proofs.ProcessPendingConsolidations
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

variable {xs : Array UInt64}
variable {j : Nat}
def readtargetLog (e : Env) (a : Args) (idx : Nat) : List Event := [
    ev e 57 (rd (ticket a idx+8) 8)]


theorem runReadTarget (ha : admitted e m a) (he : Entry m a)
    (load : u64At s.mem.read8 (ticket a idx+8) = dst a idx)
    (hi : idx < a.count)
    (h : Ready e 57 s)
    (g0 : get s 0 = addr (ticket a j))
    (g1 : get s 1 = addr (ticket a idx))
    (g2 : get s 2 = addr (a.count - idx))
    (g3 : get s 3 = addr (a.out)) :
    ∃ t, Ready e 58 t ∧
      Segment e s t (readtargetLog e a idx) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (ticket a j) ∧
      get t 1 = addr (ticket a idx) ∧
      get t 2 = addr (a.count - idx) ∧
      get t 3 = addr (a.out) ∧
      get t 8 = addr (dst a idx) := by
  let s57 := s
  have h57 : Ready e 57 s57 := h
  have b57 : s57.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s58,h58,p57,x57,r57,m57⟩ := readAt ha h57 (by decide) 8 1 8 (by decide) rfl
    (inRead ha h57 (ticketSpan he hi (off:=8) (by decide)).fit (ticketSpan he hi (off:=8) (by decide)).rd)
    (by rw [g1];exact (BitVec.ofNat_add (ticket a idx) 8).symm) (dst a idx) (by rw [b57];exact load)
  have b58 : s58.mem.read8 = s.mem.read8 := by rw [m57]
  exact ⟨_,
    h58,
    p57,
    b58,
    (by rw [r57 0 (by decide) (by decide), g0]),
    (by rw [r57 1 (by decide) (by decide), g1]),
    (by rw [r57 2 (by decide) (by decide), g2]),
    (by rw [r57 3 (by decide) (by decide), g3]),
    x57⟩

end Lantern.Proofs.ARM64.ProcessPendingConsolidations
