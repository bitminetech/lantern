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
def finalLog (e : Env) (a : Args) := [ev e 37 (rd (loc a 8) 8), ev e 38 (rd (loc a 18) 8), ev e 39, ev e 40]

theorem runFinal (ha : admitted e m a) (he : Entry m a) (w : Words)
    (h : Ready e 37 s) (bank : Bank m a s.mem.read8 (w))
    (g0 : get s 0 = addr a.store) :
    ∃ t, Ready e (if w 18 ≤ w 8 then 50 else 41) t ∧
      Segment e s t (finalLog e a) ∧
      Bank m a t.mem.read8 (w) ∧
      get t 0 = addr a.store ∧
      get t 4 = addr (w 18) := by
  let s37 := s
  have h37 : Ready e 37 s37 := h
  have b37 : Bank m a s37.mem.read8 (w) := bank
  obtain ⟨s38,h38,p37,x37,r37,m37⟩ := readAt ha h37 (by decide) 3 0 64 (by decide) rfl
    (inRead ha h37 (fit he (i:=8) (by decide)) (fun _ => Lantern.Proofs.OnTick.read he (by decide)))
    (by rw [g0];exact (BitVec.ofNat_add _ 64).symm) (w 8) (b37.value 8 (by decide))
  have b38 : Bank m a s38.mem.read8 (w) := by rw [m37]; exact b37
  obtain ⟨s39,h39,p38,x38,r38,m38⟩ := readAt ha h38 (by decide) 4 0 144 (by decide) rfl
    (inRead ha h38 (fit he (i:=18) (by decide)) (fun _ => Lantern.Proofs.OnTick.read he (by decide)))
    (by rw [r37 0 (by decide) (by decide),g0];exact (BitVec.ofNat_add _ 144).symm) (w 18) (b38.value 18 (by decide))
  have b39 : Bank m a s39.mem.read8 (w) := by rw [m38]; exact b38
  obtain ⟨s41,h41,p39,m39,r39⟩ := jump ha h39 (by decide) 3 4 rfl .CS 40 50
    (by rw [atPC,BitVec.add_assoc];rfl) rfl (w 18 ≤ w 8)
    (by rw [r38 3 (by decide) (by decide),x37,x38,val (bound (i:=8) bank (by decide)),val (bound (i:=18) bank (by decide))];rfl) (by decide)
  have b41 : Bank m a s41.mem.read8 (w) := by rw [m39]; exact b39
  exact ⟨_,
    h41,
    ((p37.join p38).join p39),
    b41,
    (by rw [r39 0, r38 0 (by decide) (by decide), r37 0 (by decide) (by decide), g0]),
    (by rw [r39 4, x38])⟩

end Lantern.Proofs.ARM64.OnTick
