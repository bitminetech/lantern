import LanternProofs.JustificationSpans
import LanternProofs.ARM64.WeighJustificationAndFinalization.CpuLemmas

namespace Lantern.Proofs.ARM64.WeighJustificationAndFinalization

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.WeighJustificationAndFinalization
open Lantern.Proofs.WeighJustificationAndFinalization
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



open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {src : Nat}

def writebitsLog (e : Env) (a : Args) : List Event := [
    ev e 110 (wr (cell a 0) 8)]


theorem runWriteBits (ha : admitted e m a) (he : Entry m a)
    (h : Ready e 110 s)
    (g0 : get s 0 = addr (a.state))
    (g2 : get s 2 = addr (pick a))
    (g4 : get s 4 = addr (a.out))
    (g6 : get s 6 = addr (bits a))
    (g7 : get s 7 = addr (header a)) :
    ∃ t, Ready e 111 t ∧
      Segment e s t (writebitsLog e a) ∧
      Wrote s.mem.read8 t.mem.read8 (cell a 0) 8 (bits a) ∧
      get t 0 = addr (a.state) ∧
      get t 2 = addr (pick a) ∧
      get t 4 = addr (a.out) ∧
      get t 7 = addr (header a) := by
  let s110 := s
  have h110 : Ready e 110 s110 := h
  have b110 : s110.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s111,h111,p110,wr110,r110⟩ := publish ha h110 (by decide)
    (cellSpan he 0 (by decide)).fit (cellSpan he 0 (by decide)).wr 6 7 0 rfl
    (by rw [g7];apply plusAddr (y:=0);unfold cell;omega) (v:=bits a) (by have := bitsBound a;omega) (by rw [ite_eq_right (by decide)];exact g6)
  rw [b110] at wr110
  have b111 := wr110
  exact ⟨_,
    h111,
    p110,
    b111,
    (by rw [r110 0, g0]),
    (by rw [r110 2, g2]),
    (by rw [r110 4, g4]),
    (by rw [r110 7, g7])⟩

end Lantern.Proofs.ARM64.WeighJustificationAndFinalization
