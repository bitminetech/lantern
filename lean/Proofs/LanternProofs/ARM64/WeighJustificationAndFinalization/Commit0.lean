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

def commit0Log (e : Env) (a : Args) : List Event := [
    ev e 100 (rd (cell a (finalIndex a+0)) 8),
    ev e 101 (wr (cell a 11) 8)]


theorem runCommit0 (ha : admitted e m a) (he : Entry m a)
    (ok : source a ≠ 0)
    (load : u64At s.mem.read8 (cell a (finalIndex a+0)) = (a.words (finalIndex a+0)).toNat)
    (h : Ready e 100 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (source a))
    (g2 : get s 2 = addr (pick a))
    (g4 : get s 4 = addr (a.out))
    (g6 : get s 6 = addr (bits a))
    (g7 : get s 7 = addr (header a)) :
    ∃ t, Ready e 102 t ∧
      Segment e s t (commit0Log e a) ∧
      Wrote s.mem.read8 t.mem.read8 (cell a 11) 8 ((a.words (finalIndex a+0)).toNat) ∧
      get t 0 = addr (a.state) ∧
      get t 1 = addr (source a) ∧
      get t 2 = addr (pick a) ∧
      get t 4 = addr (a.out) ∧
      get t 6 = addr (bits a) ∧
      get t 7 = addr (header a) := by
  let s100 := s
  have h100 : Ready e 100 s100 := h
  have b100 : s100.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s101,h101,p100,x100,r100,m100⟩ := readAt ha h100 (by decide) 8 1 0 (by decide) rfl
    (inRead ha h100 (cellSpan he (finalIndex a+0) (by have := srcOK ok;omega)).fit (cellSpan he (finalIndex a+0) (by have := srcOK ok;omega)).rd)
    (by rw [g1];rw [srcEq ok];apply plusAddr (y:=0);unfold cell;omega) ((a.words (finalIndex a+0)).toNat) (by rw [b100];exact load)
  have b101 : s101.mem.read8 = s.mem.read8 := by rw [m100]
  obtain ⟨s102,h102,p101,wr101,r101⟩ := publish ha h101 (by decide)
    (cellSpan he 11 (by decide)).fit (cellSpan he 11 (by decide)).wr 8 7 88 rfl
    (by rw [r100 7 (by decide) (by decide),g7];apply plusAddr (y:=88);unfold cell;omega) (v:=(a.words (finalIndex a+0)).toNat) (a.words (finalIndex a+0)).toNat_lt (by rw [ite_eq_right (by decide)];exact x100)
  rw [b101] at wr101
  have b102 := wr101
  exact ⟨_,
    h102,
    (p100.join p101),
    b102,
    (by rw [r101 0, r100 0 (by decide) (by decide), g0]),
    (by rw [r101 1, r100 1 (by decide) (by decide), g1]),
    (by rw [r101 2, r100 2 (by decide) (by decide), g2]),
    (by rw [r101 4, r100 4 (by decide) (by decide), g4]),
    (by rw [r101 6, r100 6 (by decide) (by decide), g6]),
    (by rw [r101 7, r100 7 (by decide) (by decide), g7])⟩

end Lantern.Proofs.ARM64.WeighJustificationAndFinalization
