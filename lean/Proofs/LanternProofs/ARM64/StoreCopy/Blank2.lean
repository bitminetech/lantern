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
def blank2Log (e : Env) (a : Args) (idx : Nat) : List Event := [
    ev e 96 (wr (cell a idx+16) 8)]


theorem runBlank2 (ha : admitted e m a) (he : Entry m a)
    (en : sufficient a)
    (hi : idx < a.validators)
    (h : Ready e 96 s)
    (g5 : get s 5 = addr (a.validators - idx))
    (g7 : get s 7 = addr (cell a idx))
    (g4 : get s 4 = addr (2^64-1)) :
    ∃ t, Ready e 97 t ∧
      Segment e s t (blank2Log e a idx) ∧
      Wrote s.mem.read8 t.mem.read8 (cell a idx+16) 8 (0) ∧
      get t 5 = addr (a.validators - idx) ∧
      get t 7 = addr (cell a idx) ∧
      get t 4 = addr (2^64-1) := by
  let s96 := s
  have h96 : Ready e 96 s96 := h
  have b96 : s96.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s97,h97,p96,wr96,r96⟩ := publish ha h96 (by decide)
    (cellSpan he en hi (off:=16) (by decide) (by decide)).fit (cellSpan he en hi (off:=16) (by decide) (by decide)).wr 31 7 16 rfl
    (by rw [g7];apply plusAddr (y:=16);omega) (v:=0) (by decide) (by rw [ite_eq_left rfl];exact (by rfl))
  rw [b96] at wr96
  have b97 := wr96
  exact ⟨_,
    h97,
    p96,
    b97,
    (by rw [r96 5, g5]),
    (by rw [r96 7, g7]),
    (by rw [r96 4, g4])⟩

end Lantern.Proofs.ARM64.StoreCopy
