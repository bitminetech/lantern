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
def secondLog (e : Env) (a : Args) (idx : Nat) : List Event := [
    ev e 52 (wr (dest a (3 * idx+1)) 8)]


theorem runSecond (ha : admitted e m a) (he : Entry m a)
    (en : sufficient a)
    (hit : available a)
    (_hi : idx < 6)
    (h : Ready e 52 s)
    (g0 : get s 0 = addr (a.out+168))
    (g1 : get s 1 = addr (payloadAddr a (3 * idx)))
    (g2 : get s 2 = addr (dest a (3 * idx)))
    (g3 : get s 3 = addr (a.out))
    (g6 : get s 6 = addr (6 - idx))
    (g5 : get s 5 = addr (a.payload (3 * idx+1)))
    (g7 : get s 7 = addr (a.payload (3 * idx+2))) :
    ∃ t, Ready e 53 t ∧
      Segment e s t (secondLog e a idx) ∧
      Wrote s.mem.read8 t.mem.read8 (dest a (3 * idx+1)) 8 (a.payload (3 * idx+1)) ∧
      get t 0 = addr (a.out+168) ∧
      get t 1 = addr (payloadAddr a (3 * idx)) ∧
      get t 2 = addr (dest a (3 * idx)) ∧
      get t 3 = addr (a.out) ∧
      get t 6 = addr (6 - idx) ∧
      get t 7 = addr (a.payload (3 * idx+2)) := by
  let s52 := s
  have h52 : Ready e 52 s52 := h
  have b52 : s52.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s53,h53,p52,wr52,r52⟩ := publish ha h52 (by decide)
    (destSpan he en hit (i:=(3 * idx+1)) (by omega)).fit (destSpan he en hit (i:=(3 * idx+1)) (by omega)).wr 5 2 8 rfl
    (by rw [g2];apply plusAddr (y:=8);unfold dest;omega) (v:=a.payload (3 * idx+1)) (by rw [← he.payload (3 * idx+1) (by omega)];exact Lantern.Reference.GetPtc.u64At_lt ..) (by rw [ite_eq_right (by decide)];exact g5)
  rw [b52] at wr52
  have b53 := wr52
  exact ⟨_,
    h53,
    p52,
    b53,
    (by rw [r52 0, g0]),
    (by rw [r52 1, g1]),
    (by rw [r52 2, g2]),
    (by rw [r52 3, g3]),
    (by rw [r52 6, g6]),
    (by rw [r52 7, g7])⟩

end Lantern.Proofs.ARM64.GetIndexedPayloadAttestation
