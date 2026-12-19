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

def commit4Log (e : Env) (a : Args) : List Event := [
    ev e 108 (rd (cell a (finalIndex a+4)) 8),
    ev e 109 (wr (cell a 15) 8)]


theorem runCommit4 (ha : admitted e m a) (he : Entry m a)
    (ok : source a ≠ 0)
    (load : u64At s.mem.read8 (cell a (finalIndex a+4)) = (a.words (finalIndex a+4)).toNat)
    (h : Ready e 108 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (source a))
    (g2 : get s 2 = addr (pick a))
    (g4 : get s 4 = addr (a.out))
    (g6 : get s 6 = addr (bits a))
    (g7 : get s 7 = addr (header a)) :
    ∃ t, Ready e 110 t ∧
      Segment e s t (commit4Log e a) ∧
      Wrote s.mem.read8 t.mem.read8 (cell a 15) 8 ((a.words (finalIndex a+4)).toNat) ∧
      get t 0 = addr (a.state) ∧
      get t 1 = addr (source a) ∧
      get t 2 = addr (pick a) ∧
      get t 4 = addr (a.out) ∧
      get t 6 = addr (bits a) ∧
      get t 7 = addr (header a) := by
  let s108 := s
  have h108 : Ready e 108 s108 := h
  have b108 : s108.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s109,h109,p108,x108,r108,m108⟩ := readAt ha h108 (by decide) 8 1 32 (by decide) rfl
    (inRead ha h108 (cellSpan he (finalIndex a+4) (by have := srcOK ok;omega)).fit (cellSpan he (finalIndex a+4) (by have := srcOK ok;omega)).rd)
    (by rw [g1];rw [srcEq ok];apply plusAddr (y:=32);unfold cell;omega) ((a.words (finalIndex a+4)).toNat) (by rw [b108];exact load)
  have b109 : s109.mem.read8 = s.mem.read8 := by rw [m108]
  obtain ⟨s110,h110,p109,wr109,r109⟩ := publish ha h109 (by decide)
    (cellSpan he 15 (by decide)).fit (cellSpan he 15 (by decide)).wr 8 7 120 rfl
    (by rw [r108 7 (by decide) (by decide),g7];apply plusAddr (y:=120);unfold cell;omega) (v:=(a.words (finalIndex a+4)).toNat) (a.words (finalIndex a+4)).toNat_lt (by rw [ite_eq_right (by decide)];exact x108)
  rw [b109] at wr109
  have b110 := wr109
  exact ⟨_,
    h110,
    (p108.join p109),
    b110,
    (by rw [r109 0, r108 0 (by decide) (by decide), g0]),
    (by rw [r109 1, r108 1 (by decide) (by decide), g1]),
    (by rw [r109 2, r108 2 (by decide) (by decide), g2]),
    (by rw [r109 4, r108 4 (by decide) (by decide), g4]),
    (by rw [r109 6, r108 6 (by decide) (by decide), g6]),
    (by rw [r109 7, r108 7 (by decide) (by decide), g7])⟩

end Lantern.Proofs.ARM64.WeighJustificationAndFinalization
