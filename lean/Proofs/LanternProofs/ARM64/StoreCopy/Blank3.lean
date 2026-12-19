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
def blank3Log (e : Env) (a : Args) (idx : Nat) : List Event := [
    ev e 97 (wr (cell a idx+24) 8)]


theorem runBlank3 (ha : admitted e m a) (he : Entry m a)
    (en : sufficient a)
    (hi : idx < a.validators)
    (h : Ready e 97 s)
    (g5 : get s 5 = addr (a.validators - idx))
    (g7 : get s 7 = addr (cell a idx))
    (g4 : get s 4 = addr (2^64-1)) :
    ∃ t, Ready e 98 t ∧
      Segment e s t (blank3Log e a idx) ∧
      Wrote s.mem.read8 t.mem.read8 (cell a idx+24) 8 (0) ∧
      get t 5 = addr (a.validators - idx) ∧
      get t 7 = addr (cell a idx) ∧
      get t 4 = addr (2^64-1) := by
  let s97 := s
  have h97 : Ready e 97 s97 := h
  have b97 : s97.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s98,h98,p97,wr97,r97⟩ := publish ha h97 (by decide)
    (cellSpan he en hi (off:=24) (by decide) (by decide)).fit (cellSpan he en hi (off:=24) (by decide) (by decide)).wr 31 7 24 rfl
    (by rw [g7];apply plusAddr (y:=24);omega) (v:=0) (by decide) (by rw [ite_eq_left rfl];exact (by rfl))
  rw [b97] at wr97
  have b98 := wr97
  exact ⟨_,
    h98,
    p97,
    b98,
    (by rw [r97 5, g5]),
    (by rw [r97 7, g7]),
    (by rw [r97 4, g4])⟩

end Lantern.Proofs.ARM64.StoreCopy
