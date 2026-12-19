import LanternProofs.PayloadIndexArithmetic
import LanternProofs.ARM64.GetIndexedPayloadAttestation.CpuLemmas

namespace Lantern.Proofs.ARM64.GetIndexedPayloadAttestation

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.GetIndexedPayloadAttestation
open Lantern.Proofs.GetIndexedPayloadAttestation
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
open Lantern.Reference.GetPtc (count width slotsPerEpoch)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {j : Nat}
def thirdLog (e : Env) (a : Args) (idx : Nat) : List Event := [
    ev e 53 (wr (dest a (3 * idx+2)) 8)]


theorem runThird (ha : admitted e m a) (he : Entry m a)
    (en : sufficient a)
    (hit : available a)
    (_hi : idx < 6)
    (h : Ready e 53 s)
    (g0 : get s 0 = addr (a.out+168))
    (g1 : get s 1 = addr (payloadAddr a (3 * idx)))
    (g2 : get s 2 = addr (dest a (3 * idx)))
    (g3 : get s 3 = addr (a.out))
    (g6 : get s 6 = addr (6 - idx))
    (g7 : get s 7 = addr (a.payload (3 * idx+2))) :
    ∃ t, Ready e 54 t ∧
      Segment e s t (thirdLog e a idx) ∧
      Wrote s.mem.read8 t.mem.read8 (dest a (3 * idx+2)) 8 (a.payload (3 * idx+2)) ∧
      get t 0 = addr (a.out+168) ∧
      get t 1 = addr (payloadAddr a (3 * idx)) ∧
      get t 2 = addr (dest a (3 * idx)) ∧
      get t 3 = addr (a.out) ∧
      get t 6 = addr (6 - idx) := by
  let s53 := s
  have h53 : Ready e 53 s53 := h
  have b53 : s53.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s54,h54,p53,wr53,r53⟩ := publish ha h53 (by decide)
    (destSpan he en hit (i:=(3 * idx+2)) (by omega)).fit (destSpan he en hit (i:=(3 * idx+2)) (by omega)).wr 7 2 16 rfl
    (by rw [g2];apply plusAddr (y:=16);unfold dest;omega) (v:=a.payload (3 * idx+2)) (by rw [← he.payload (3 * idx+2) (by omega)];exact Lantern.Reference.GetPtc.u64At_lt ..) (by rw [ite_eq_right (by decide)];exact g7)
  rw [b53] at wr53
  have b54 := wr53
  exact ⟨_,
    h54,
    p53,
    b54,
    (by rw [r53 0, g0]),
    (by rw [r53 1, g1]),
    (by rw [r53 2, g2]),
    (by rw [r53 3, g3]),
    (by rw [r53 6, g6])⟩

end Lantern.Proofs.ARM64.GetIndexedPayloadAttestation
