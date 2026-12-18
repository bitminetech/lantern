import LanternProofs.OnTickCalc
import LanternProofs.OnTick
import LanternProofs.ARM64.OnTick.Basic

namespace Lantern.Proofs.ARM64.OnTick

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.OnTick Lantern.Proofs.OnTick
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


open Lantern.Reference.OnTickPerSlot (slotsPerEpoch)
open Lantern.Reference.ForkDataRoot (Wrote)
def beforeLog (e : Env) (_a : Args) := [ev e 6, ev e 7]

theorem runBefore (ha : admitted e m a) (_he : Entry m a) (w : Words)
    (h : Ready e 6 s) (bank : Bank m a s.mem.read8 (w))
    (g0 : get s 0 = addr a.store)
    (g2 : get s 2 = addr a.verdict)
    (g3 : get s 3 = addr (w 53))
    (g4 : get s 4 = addr (w 2))
    (g5 : get s 5 = addr (w 1))
    (g6 : get s 6 = addr (w 52)) :
    ∃ t, Ready e (if w 1 < w 2 then 52 else 8) t ∧
      Segment e s t (beforeLog e a) ∧
      Bank m a t.mem.read8 (w) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr a.store ∧
      get t 2 = addr a.verdict ∧
      get t 3 = addr (w 53) ∧
      get t 4 = addr (w 2) ∧
      get t 5 = addr (w 1) ∧
      get t 6 = addr (w 52) := by
  let s6 := s
  have h6 : Ready e 6 s6 := h
  have b6 : Bank m a s6.mem.read8 (w) := bank
  obtain ⟨s8,h8,p6,m6,r6⟩ := jump ha h6 (by decide) 5 4 rfl .CC 180 52
    (by rw [atPC,BitVec.add_assoc];rfl) rfl (w 1 < w 2)
    (by rw [g5,g4,val (bound (i:=1) bank (by decide)),val (bound (i:=2) bank (by decide))];rfl) (by decide)
  have b8 : Bank m a s8.mem.read8 (w) := by rw [m6]; exact b6
  exact ⟨_,
    h8,
    p6,
    b8,
    by rw [m6],
    (by rw [r6 0, g0]),
    (by rw [r6 2, g2]),
    (by rw [r6 3, g3]),
    (by rw [r6 4, g4]),
    (by rw [r6 5, g5]),
    (by rw [r6 6, g6])⟩

end Lantern.Proofs.ARM64.OnTick
