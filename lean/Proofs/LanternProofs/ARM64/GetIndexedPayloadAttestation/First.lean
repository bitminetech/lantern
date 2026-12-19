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
def firstLog (e : Env) (a : Args) (idx : Nat) : List Event := [
    ev e 48 (rd (payloadAddr a (3 * idx)) 8),
    ev e 49 (rd (payloadAddr a (3 * idx+1)) 8),
    ev e 50 (rd (payloadAddr a (3 * idx+2)) 8),
    ev e 51 (wr (dest a (3 * idx)) 8)]


theorem runFirst (ha : admitted e m a) (he : Entry m a)
    (read : Unchanged m a s.mem.read8)
    (en : sufficient a)
    (hit : available a)
    (_hi : idx < 6)
    (h : Ready e 48 s)
    (g0 : get s 0 = addr (a.out+168))
    (g1 : get s 1 = addr (payloadAddr a (3 * idx)))
    (g2 : get s 2 = addr (dest a (3 * idx)))
    (g3 : get s 3 = addr (a.out))
    (g6 : get s 6 = addr (6 - idx)) :
    ∃ t, Ready e 52 t ∧
      Segment e s t (firstLog e a idx) ∧
      Wrote s.mem.read8 t.mem.read8 (dest a (3 * idx)) 8 (a.payload (3 * idx)) ∧
      get t 0 = addr (a.out+168) ∧
      get t 1 = addr (payloadAddr a (3 * idx)) ∧
      get t 2 = addr (dest a (3 * idx)) ∧
      get t 3 = addr (a.out) ∧
      get t 6 = addr (6 - idx) ∧
      get t 5 = addr (a.payload (3 * idx+1)) ∧
      get t 7 = addr (a.payload (3 * idx+2)) := by
  let s48 := s
  have h48 : Ready e 48 s48 := h
  have b48 : s48.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s49,h49,p48,x48,r48,m48⟩ := readAt ha h48 (by decide) 4 1 0 (by decide) rfl
    (inRead ha h48 (payloadSpan he (i:=(3 * idx)) (by omega)).fit (payloadSpan he (i:=(3 * idx)) (by omega)).rd)
    (by rw [g1];exact BitVec.add_zero _) (a.payload (3 * idx)) (by rw [b48];exact read.readPayload he (by omega))
  have b49 : s49.mem.read8 = s.mem.read8 := by rw [m48]
  obtain ⟨s50,h50,p49,x49,r49,m49⟩ := readAt ha h49 (by decide) 5 1 8 (by decide) rfl
    (inRead ha h49 (payloadSpan he (i:=(3 * idx+1)) (by omega)).fit (payloadSpan he (i:=(3 * idx+1)) (by omega)).rd)
    (by rw [r48 1 (by decide) (by decide),g1];apply plusAddr (y:=8);unfold payloadAddr;omega) (a.payload (3 * idx+1)) (by rw [b49];exact read.readPayload he (by omega))
  have b50 : s50.mem.read8 = s.mem.read8 := by rw [m49];exact b49
  obtain ⟨s51,h51,p50,x50,r50,m50⟩ := readAt ha h50 (by decide) 7 1 16 (by decide) rfl
    (inRead ha h50 (payloadSpan he (i:=(3 * idx+2)) (by omega)).fit (payloadSpan he (i:=(3 * idx+2)) (by omega)).rd)
    (by rw [r49 1 (by decide) (by decide),r48 1 (by decide) (by decide),g1];apply plusAddr (y:=16);unfold payloadAddr;omega) (a.payload (3 * idx+2)) (by rw [b50];exact read.readPayload he (by omega))
  have b51 : s51.mem.read8 = s.mem.read8 := by rw [m50];exact b50
  obtain ⟨s52,h52,p51,wr51,r51⟩ := publish ha h51 (by decide)
    (destSpan he en hit (i:=(3 * idx)) (by omega)).fit (destSpan he en hit (i:=(3 * idx)) (by omega)).wr 4 2 0 rfl
    (by rw [r50 2 (by decide) (by decide),r49 2 (by decide) (by decide),r48 2 (by decide) (by decide),g2];exact BitVec.add_zero _) (v:=a.payload (3 * idx)) (by rw [← he.payload (3 * idx) (by omega)];exact Lantern.Reference.GetPtc.u64At_lt ..) (by rw [ite_eq_right (by decide)];exact (by rw [r50 4 (by decide) (by decide), r49 4 (by decide) (by decide), x48]))
  rw [b51] at wr51
  have b52 := wr51
  exact ⟨_,
    h52,
    (((p48.join p49).join p50).join p51),
    b52,
    (by rw [r51 0, r50 0 (by decide) (by decide), r49 0 (by decide) (by decide), r48 0 (by decide) (by decide), g0]),
    (by rw [r51 1, r50 1 (by decide) (by decide), r49 1 (by decide) (by decide), r48 1 (by decide) (by decide), g1]),
    (by rw [r51 2, r50 2 (by decide) (by decide), r49 2 (by decide) (by decide), r48 2 (by decide) (by decide), g2]),
    (by rw [r51 3, r50 3 (by decide) (by decide), r49 3 (by decide) (by decide), r48 3 (by decide) (by decide), g3]),
    (by rw [r51 6, r50 6 (by decide) (by decide), r49 6 (by decide) (by decide), r48 6 (by decide) (by decide), g6]),
    (by rw [r51 5, r50 5 (by decide) (by decide), x49]),
    (by rw [r51 7, x50])⟩

end Lantern.Proofs.ARM64.GetIndexedPayloadAttestation
