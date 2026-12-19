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

def commit1Log (e : Env) (a : Args) : List Event := [
    ev e 102 (rd (cell a (finalIndex a+1)) 8),
    ev e 103 (wr (cell a 12) 8)]


theorem runCommit1 (ha : admitted e m a) (he : Entry m a)
    (ok : source a ≠ 0)
    (load : u64At s.mem.read8 (cell a (finalIndex a+1)) = (a.words (finalIndex a+1)).toNat)
    (h : Ready e 102 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (source a))
    (g2 : get s 2 = addr (pick a))
    (g4 : get s 4 = addr (a.out))
    (g6 : get s 6 = addr (bits a))
    (g7 : get s 7 = addr (header a)) :
    ∃ t, Ready e 104 t ∧
      Segment e s t (commit1Log e a) ∧
      Wrote s.mem.read8 t.mem.read8 (cell a 12) 8 ((a.words (finalIndex a+1)).toNat) ∧
      get t 0 = addr (a.state) ∧
      get t 1 = addr (source a) ∧
      get t 2 = addr (pick a) ∧
      get t 4 = addr (a.out) ∧
      get t 6 = addr (bits a) ∧
      get t 7 = addr (header a) := by
  let s102 := s
  have h102 : Ready e 102 s102 := h
  have b102 : s102.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s103,h103,p102,x102,r102,m102⟩ := readAt ha h102 (by decide) 8 1 8 (by decide) rfl
    (inRead ha h102 (cellSpan he (finalIndex a+1) (by have := srcOK ok;omega)).fit (cellSpan he (finalIndex a+1) (by have := srcOK ok;omega)).rd)
    (by rw [g1];rw [srcEq ok];apply plusAddr (y:=8);unfold cell;omega) ((a.words (finalIndex a+1)).toNat) (by rw [b102];exact load)
  have b103 : s103.mem.read8 = s.mem.read8 := by rw [m102]
  obtain ⟨s104,h104,p103,wr103,r103⟩ := publish ha h103 (by decide)
    (cellSpan he 12 (by decide)).fit (cellSpan he 12 (by decide)).wr 8 7 96 rfl
    (by rw [r102 7 (by decide) (by decide),g7];apply plusAddr (y:=96);unfold cell;omega) (v:=(a.words (finalIndex a+1)).toNat) (a.words (finalIndex a+1)).toNat_lt (by rw [ite_eq_right (by decide)];exact x102)
  rw [b103] at wr103
  have b104 := wr103
  exact ⟨_,
    h104,
    (p102.join p103),
    b104,
    (by rw [r103 0, r102 0 (by decide) (by decide), g0]),
    (by rw [r103 1, r102 1 (by decide) (by decide), g1]),
    (by rw [r103 2, r102 2 (by decide) (by decide), g2]),
    (by rw [r103 4, r102 4 (by decide) (by decide), g4]),
    (by rw [r103 6, r102 6 (by decide) (by decide), g6]),
    (by rw [r103 7, r102 7 (by decide) (by decide), g7])⟩

end Lantern.Proofs.ARM64.WeighJustificationAndFinalization
