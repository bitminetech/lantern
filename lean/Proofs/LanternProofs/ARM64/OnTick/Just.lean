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
def justLog (e : Env) (a : Args) := [ev e 24 (rd (loc a 3) 8), ev e 25 (rd (loc a 13) 8), ev e 26, ev e 27]

theorem runJust (ha : admitted e m a) (he : Entry m a) (w : Words)
    (h : Ready e 24 s) (bank : Bank m a s.mem.read8 (w))
    (g0 : get s 0 = addr a.store) :
    ∃ t, Ready e (if w 13 ≤ w 3 then 37 else 28) t ∧
      Segment e s t (justLog e a) ∧
      Bank m a t.mem.read8 (w) ∧
      get t 0 = addr a.store ∧
      get t 4 = addr (w 13) := by
  let s24 := s
  have h24 : Ready e 24 s24 := h
  have b24 : Bank m a s24.mem.read8 (w) := bank
  obtain ⟨s25,h25,p24,x24,r24,m24⟩ := readAt ha h24 (by decide) 3 0 24 (by decide) rfl
    (inRead ha h24 (fit he (i:=3) (by decide)) (fun _ => Lantern.Proofs.OnTick.read he (by decide)))
    (by rw [g0];exact (BitVec.ofNat_add _ 24).symm) (w 3) (b24.value 3 (by decide))
  have b25 : Bank m a s25.mem.read8 (w) := by rw [m24]; exact b24
  obtain ⟨s26,h26,p25,x25,r25,m25⟩ := readAt ha h25 (by decide) 4 0 104 (by decide) rfl
    (inRead ha h25 (fit he (i:=13) (by decide)) (fun _ => Lantern.Proofs.OnTick.read he (by decide)))
    (by rw [r24 0 (by decide) (by decide),g0];exact (BitVec.ofNat_add _ 104).symm) (w 13) (b25.value 13 (by decide))
  have b26 : Bank m a s26.mem.read8 (w) := by rw [m25]; exact b25
  obtain ⟨s28,h28,p26,m26,r26⟩ := jump ha h26 (by decide) 3 4 rfl .CS 40 37
    (by rw [atPC,BitVec.add_assoc];rfl) rfl (w 13 ≤ w 3)
    (by rw [r25 3 (by decide) (by decide),x24,x25,val (bound (i:=3) bank (by decide)),val (bound (i:=13) bank (by decide))];rfl) (by decide)
  have b28 : Bank m a s28.mem.read8 (w) := by rw [m26]; exact b26
  exact ⟨_,
    h28,
    ((p24.join p25).join p26),
    b28,
    (by rw [r26 0, r25 0 (by decide) (by decide), r24 0 (by decide) (by decide), g0]),
    (by rw [r26 4, x25])⟩

end Lantern.Proofs.ARM64.OnTick
