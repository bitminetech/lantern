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
def countLog (e : Env) (a : Args) : List Event := [
    ev e 5 (rd (a.store+288) 8),
    ev e 6,
    ev e 7]


theorem runCount (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read8 = m)
    (h : Ready e 5 s)
    (g0 : get s 0 = addr (a.store))
    (g2 : get s 2 = addr (a.out))
    (g5 : get s 5 = addr (a.validators))
    (g4 : get s 4 = addr (a.nodes)) :
    ∃ t, Ready e (if a.validators < a.count then 103 else 8) t ∧
      Segment e s t (countLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.store) ∧
      get t 2 = addr (a.out) ∧
      get t 5 = addr (a.validators) ∧
      get t 4 = addr (a.nodes) := by
  let s5 := s
  have h5 : Ready e 5 s5 := h
  have b5 : s5.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s6,h6,p5,x5,r5,m5⟩ := readAt ha h5 (by decide) 7 0 288 (by decide) rfl
    (inRead ha h5 (storeSpan he (off:=288) (by decide) (by decide)).fit (storeSpan he (off:=288) (by decide) (by decide)).rd)
    (by rw [g0];apply plusAddr (y:=288);omega) (a.count) (by rw [b5,orig];exact he.count)
  have b6 : s6.mem.read8 = s.mem.read8 := by rw [m5]
  obtain ⟨s7,h7,p6,flags6,m6,r6⟩ := compareStep ha h6 (by decide) 5 7 rfl
  have b7 : s7.mem.read8 = s.mem.read8 := by rw [m6];exact b6
  obtain ⟨s8,h8,p7,m7,r7⟩ := branch ha h7 (by decide) (j:=103) .CC 384
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (a.validators < a.count)
    (by rw [flags6,subZero,r5 5 (by decide) (by decide),g5,x5,addrVal (by have := bounds he;omega : a.validators < 2^64),addrVal (by have := bounds he;omega : a.count < 2^64)])
  have b8 : s8.mem.read8 = s.mem.read8 := by rw [m7];exact b7
  exact ⟨_,
    h8,
    ((p5.join p6).join p7),
    b8,
    (by rw [r7 0, r6 0, r5 0 (by decide) (by decide), g0]),
    (by rw [r7 2, r6 2, r5 2 (by decide) (by decide), g2]),
    (by rw [r7 5, r6 5, r5 5 (by decide) (by decide), g5]),
    (by rw [r7 4, r6 4, r5 4 (by decide) (by decide), g4])⟩

end Lantern.Proofs.ARM64.StoreCopy
