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

def move1Log (e : Env) (a : Args) : List Event := [
    ev e 113 (rd (cell a 7) 8),
    ev e 114 (wr (cell a 2) 8)]


theorem runMove1 (ha : admitted e m a) (he : Entry m a)
    (load : u64At s.mem.read8 (cell a 7) = (a.words 7).toNat)
    (h : Ready e 113 s)
    (g0 : get s 0 = addr (a.state))
    (g2 : get s 2 = addr (pick a))
    (g4 : get s 4 = addr (a.out))
    (g7 : get s 7 = addr (header a)) :
    ∃ t, Ready e 115 t ∧
      Segment e s t (move1Log e a) ∧
      Wrote s.mem.read8 t.mem.read8 (cell a 2) 8 ((a.words 7).toNat) ∧
      get t 0 = addr (a.state) ∧
      get t 2 = addr (pick a) ∧
      get t 4 = addr (a.out) ∧
      get t 7 = addr (header a) := by
  let s113 := s
  have h113 : Ready e 113 s113 := h
  have b113 : s113.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s114,h114,p113,x113,r113,m113⟩ := readAt ha h113 (by decide) 8 7 56 (by decide) rfl
    (inRead ha h113 (cellSpan he 7 (by decide)).fit (cellSpan he 7 (by decide)).rd)
    (by rw [g7];apply plusAddr (y:=56);unfold cell;omega) ((a.words 7).toNat) (by rw [b113];exact load)
  have b114 : s114.mem.read8 = s.mem.read8 := by rw [m113]
  obtain ⟨s115,h115,p114,wr114,r114⟩ := publish ha h114 (by decide)
    (cellSpan he 2 (by decide)).fit (cellSpan he 2 (by decide)).wr 8 7 16 rfl
    (by rw [r113 7 (by decide) (by decide),g7];apply plusAddr (y:=16);unfold cell;omega) (v:=(a.words 7).toNat) (a.words 7).toNat_lt (by rw [ite_eq_right (by decide)];exact x113)
  rw [b114] at wr114
  have b115 := wr114
  exact ⟨_,
    h115,
    (p113.join p114),
    b115,
    (by rw [r114 0, r113 0 (by decide) (by decide), g0]),
    (by rw [r114 2, r113 2 (by decide) (by decide), g2]),
    (by rw [r114 4, r113 4 (by decide) (by decide), g4]),
    (by rw [r114 7, r113 7 (by decide) (by decide), g7])⟩

end Lantern.Proofs.ARM64.WeighJustificationAndFinalization
