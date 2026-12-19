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

def move2Log (e : Env) (a : Args) : List Event := [
    ev e 115 (rd (cell a 8) 8),
    ev e 116 (wr (cell a 3) 8)]


theorem runMove2 (ha : admitted e m a) (he : Entry m a)
    (load : u64At s.mem.read8 (cell a 8) = (a.words 8).toNat)
    (h : Ready e 115 s)
    (g0 : get s 0 = addr (a.state))
    (g2 : get s 2 = addr (pick a))
    (g4 : get s 4 = addr (a.out))
    (g7 : get s 7 = addr (header a)) :
    ∃ t, Ready e 117 t ∧
      Segment e s t (move2Log e a) ∧
      Wrote s.mem.read8 t.mem.read8 (cell a 3) 8 ((a.words 8).toNat) ∧
      get t 0 = addr (a.state) ∧
      get t 2 = addr (pick a) ∧
      get t 4 = addr (a.out) ∧
      get t 7 = addr (header a) := by
  let s115 := s
  have h115 : Ready e 115 s115 := h
  have b115 : s115.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s116,h116,p115,x115,r115,m115⟩ := readAt ha h115 (by decide) 8 7 64 (by decide) rfl
    (inRead ha h115 (cellSpan he 8 (by decide)).fit (cellSpan he 8 (by decide)).rd)
    (by rw [g7];apply plusAddr (y:=64);unfold cell;omega) ((a.words 8).toNat) (by rw [b115];exact load)
  have b116 : s116.mem.read8 = s.mem.read8 := by rw [m115]
  obtain ⟨s117,h117,p116,wr116,r116⟩ := publish ha h116 (by decide)
    (cellSpan he 3 (by decide)).fit (cellSpan he 3 (by decide)).wr 8 7 24 rfl
    (by rw [r115 7 (by decide) (by decide),g7];apply plusAddr (y:=24);unfold cell;omega) (v:=(a.words 8).toNat) (a.words 8).toNat_lt (by rw [ite_eq_right (by decide)];exact x115)
  rw [b116] at wr116
  have b117 := wr116
  exact ⟨_,
    h117,
    (p115.join p116),
    b117,
    (by rw [r116 0, r115 0 (by decide) (by decide), g0]),
    (by rw [r116 2, r115 2 (by decide) (by decide), g2]),
    (by rw [r116 4, r115 4 (by decide) (by decide), g4]),
    (by rw [r116 7, r115 7 (by decide) (by decide), g7])⟩

end Lantern.Proofs.ARM64.WeighJustificationAndFinalization
