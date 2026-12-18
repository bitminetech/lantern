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
def startLog (e : Env) (a : Args) := [ev e 0 (rd (loc a 53) 8), ev e 1 (rd (loc a 2) 8), ev e 2 (rd (loc a 1) 8), ev e 3 (rd (loc a 52) 8), ev e 4, ev e 5]

theorem runStart (ha : admitted e m a) (he : Entry m a) (w : Words)
    (h : Ready e 0 s) (bank : Bank m a s.mem.read8 (w))
    (g0 : get s 0 = addr a.store)
    (g1 : get s 1 = addr a.time)
    (g2 : get s 2 = addr a.verdict) :
    ∃ t, Ready e (if w 53 < w 2 then 52 else 6) t ∧
      Segment e s t (startLog e a) ∧
      Bank m a t.mem.read8 (w) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr a.store ∧
      get t 2 = addr a.verdict ∧
      get t 3 = addr (w 53) ∧
      get t 4 = addr (w 2) ∧
      get t 5 = addr (w 1) ∧
      get t 6 = addr (w 52) := by
  let s0 := s
  have h0 : Ready e 0 s0 := h
  have b0 : Bank m a s0.mem.read8 (w) := bank
  obtain ⟨s1,h1,p0,x0,r0,m0⟩ := readAt ha h0 (by decide) 3 1 0 (by decide) rfl
    (inRead ha h0 (fit he (i:=53) (by decide)) (fun _ => Lantern.Proofs.OnTick.read he (by decide)))
    (by rw [g1];exact BitVec.add_zero _) (w 53) (b0.value 53 (by decide))
  have b1 : Bank m a s1.mem.read8 (w) := by rw [m0]; exact b0
  obtain ⟨s2,h2,p1,x1,r1,m1⟩ := readAt ha h1 (by decide) 4 0 16 (by decide) rfl
    (inRead ha h1 (fit he (i:=2) (by decide)) (fun _ => Lantern.Proofs.OnTick.read he (by decide)))
    (by rw [r0 0 (by decide) (by decide),g0];exact (BitVec.ofNat_add _ 16).symm) (w 2) (b1.value 2 (by decide))
  have b2 : Bank m a s2.mem.read8 (w) := by rw [m1]; exact b1
  obtain ⟨s3,h3,p2,x2,r2,m2⟩ := readAt ha h2 (by decide) 5 0 8 (by decide) rfl
    (inRead ha h2 (fit he (i:=1) (by decide)) (fun _ => Lantern.Proofs.OnTick.read he (by decide)))
    (by rw [r1 0 (by decide) (by decide),r0 0 (by decide) (by decide),g0];exact (BitVec.ofNat_add _ 8).symm) (w 1) (b2.value 1 (by decide))
  have b3 : Bank m a s3.mem.read8 (w) := by rw [m2]; exact b2
  obtain ⟨s4,h4,p3,x3,r3,m3⟩ := readAt ha h3 (by decide) 6 0 416 (by decide) rfl
    (inRead ha h3 (fit he (i:=52) (by decide)) (fun _ => Lantern.Proofs.OnTick.read he (by decide)))
    (by rw [r2 0 (by decide) (by decide),r1 0 (by decide) (by decide),r0 0 (by decide) (by decide),g0];exact (BitVec.ofNat_add _ 416).symm) (w 52) (b3.value 52 (by decide))
  have b4 : Bank m a s4.mem.read8 (w) := by rw [m3]; exact b3
  obtain ⟨s6,h6,p4,m4,r4⟩ := jump ha h4 (by decide) 3 4 rfl .CC 188 52
    (by rw [atPC,BitVec.add_assoc];rfl) rfl (w 53 < w 2)
    (by rw [r3 3 (by decide) (by decide),r2 3 (by decide) (by decide),r1 3 (by decide) (by decide),x0,r3 4 (by decide) (by decide),r2 4 (by decide) (by decide),x1,val (bound (i:=53) bank (by decide)),val (bound (i:=2) bank (by decide))];rfl) (by decide)
  have b6 : Bank m a s6.mem.read8 (w) := by rw [m4]; exact b4
  exact ⟨_,
    h6,
    ((((p0.join p1).join p2).join p3).join p4),
    b6,
    by rw [m4,m3,m2,m1,m0],
    (by rw [r4 0, r3 0 (by decide) (by decide), r2 0 (by decide) (by decide), r1 0 (by decide) (by decide), r0 0 (by decide) (by decide), g0]),
    (by rw [r4 2, r3 2 (by decide) (by decide), r2 2 (by decide) (by decide), r1 2 (by decide) (by decide), r0 2 (by decide) (by decide), g2]),
    (by rw [r4 3, r3 3 (by decide) (by decide), r2 3 (by decide) (by decide), r1 3 (by decide) (by decide), x0]),
    (by rw [r4 4, r3 4 (by decide) (by decide), r2 4 (by decide) (by decide), x1]),
    (by rw [r4 5, r3 5 (by decide) (by decide), x2]),
    (by rw [r4 6, x3])⟩

end Lantern.Proofs.ARM64.OnTick
