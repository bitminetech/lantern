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
def finalcopyLog (e : Env) (a : Args) := [ev e 41 (wr (loc a 8) 8), ev e 42 (rd (loc a 19) 8), ev e 43 (wr (loc a 9) 8), ev e 44 (rd (loc a 20) 8), ev e 45 (wr (loc a 10) 8), ev e 46 (rd (loc a 21) 8), ev e 47 (wr (loc a 11) 8), ev e 48 (rd (loc a 22) 8), ev e 49 (wr (loc a 12) 8)]

theorem runFinalCopy (ha : admitted e m a) (he : Entry m a) (w : Words)
    (h : Ready e 41 s) (bank : Bank m a s.mem.read8 (w))
    (g0 : get s 0 = addr a.store)
    (g4 : get s 4 = addr (w 18)) :
    ∃ t, Ready e 50 t ∧
      Segment e s t (finalcopyLog e a) ∧
      Bank m a t.mem.read8 (copy w 8) ∧
      get t 0 = addr a.store := by
  let s41 := s
  have h41 : Ready e 41 s41 := h
  have b41 : Bank m a s41.mem.read8 (w) := bank
  obtain ⟨s42,h42,p41,wr41,r41⟩ := publish ha h41 (by decide)
    (fit he (i:=8) (by decide)) (fun _ => Lantern.Proofs.OnTick.write (by decide)) 4 0 64 rfl
    (by rw [g0];exact (BitVec.ofNat_add _ 64).symm) (v:=w 18) (bound (i:=18) bank (by decide)) g4
  have b42 := b41.put he (i:=8) (by decide) wr41
  obtain ⟨s43,h43,p42,x42,r42,m42⟩ := readAt ha h42 (by decide) 4 0 152 (by decide) rfl
    (inRead ha h42 (fit he (i:=19) (by decide)) (fun _ => Lantern.Proofs.OnTick.read he (by decide)))
    (by rw [r41 0,g0];exact (BitVec.ofNat_add _ 152).symm) (w 19) (b42.value 19 (by decide))
  have b43 : Bank m a s43.mem.read8 (set (w) 8 (w 18)) := by rw [m42]; exact b42
  obtain ⟨s44,h44,p43,wr43,r43⟩ := publish ha h43 (by decide)
    (fit he (i:=9) (by decide)) (fun _ => Lantern.Proofs.OnTick.write (by decide)) 4 0 72 rfl
    (by rw [r42 0 (by decide) (by decide),r41 0,g0];exact (BitVec.ofNat_add _ 72).symm) (v:=w 19) (bound (i:=19) bank (by decide)) x42
  have b44 := b43.put he (i:=9) (by decide) wr43
  obtain ⟨s45,h45,p44,x44,r44,m44⟩ := readAt ha h44 (by decide) 4 0 160 (by decide) rfl
    (inRead ha h44 (fit he (i:=20) (by decide)) (fun _ => Lantern.Proofs.OnTick.read he (by decide)))
    (by rw [r43 0,r42 0 (by decide) (by decide),r41 0,g0];exact (BitVec.ofNat_add _ 160).symm) (w 20) (b44.value 20 (by decide))
  have b45 : Bank m a s45.mem.read8 (set (set (w) 8 (w 18)) 9 (w 19)) := by rw [m44]; exact b44
  obtain ⟨s46,h46,p45,wr45,r45⟩ := publish ha h45 (by decide)
    (fit he (i:=10) (by decide)) (fun _ => Lantern.Proofs.OnTick.write (by decide)) 4 0 80 rfl
    (by rw [r44 0 (by decide) (by decide),r43 0,r42 0 (by decide) (by decide),r41 0,g0];exact (BitVec.ofNat_add _ 80).symm) (v:=w 20) (bound (i:=20) bank (by decide)) x44
  have b46 := b45.put he (i:=10) (by decide) wr45
  obtain ⟨s47,h47,p46,x46,r46,m46⟩ := readAt ha h46 (by decide) 4 0 168 (by decide) rfl
    (inRead ha h46 (fit he (i:=21) (by decide)) (fun _ => Lantern.Proofs.OnTick.read he (by decide)))
    (by rw [r45 0,r44 0 (by decide) (by decide),r43 0,r42 0 (by decide) (by decide),r41 0,g0];exact (BitVec.ofNat_add _ 168).symm) (w 21) (b46.value 21 (by decide))
  have b47 : Bank m a s47.mem.read8 (set (set (set (w) 8 (w 18)) 9 (w 19)) 10 (w 20)) := by rw [m46]; exact b46
  obtain ⟨s48,h48,p47,wr47,r47⟩ := publish ha h47 (by decide)
    (fit he (i:=11) (by decide)) (fun _ => Lantern.Proofs.OnTick.write (by decide)) 4 0 88 rfl
    (by rw [r46 0 (by decide) (by decide),r45 0,r44 0 (by decide) (by decide),r43 0,r42 0 (by decide) (by decide),r41 0,g0];exact (BitVec.ofNat_add _ 88).symm) (v:=w 21) (bound (i:=21) bank (by decide)) x46
  have b48 := b47.put he (i:=11) (by decide) wr47
  obtain ⟨s49,h49,p48,x48,r48,m48⟩ := readAt ha h48 (by decide) 4 0 176 (by decide) rfl
    (inRead ha h48 (fit he (i:=22) (by decide)) (fun _ => Lantern.Proofs.OnTick.read he (by decide)))
    (by rw [r47 0,r46 0 (by decide) (by decide),r45 0,r44 0 (by decide) (by decide),r43 0,r42 0 (by decide) (by decide),r41 0,g0];exact (BitVec.ofNat_add _ 176).symm) (w 22) (b48.value 22 (by decide))
  have b49 : Bank m a s49.mem.read8 (set (set (set (set (w) 8 (w 18)) 9 (w 19)) 10 (w 20)) 11 (w 21)) := by rw [m48]; exact b48
  obtain ⟨s50,h50,p49,wr49,r49⟩ := publish ha h49 (by decide)
    (fit he (i:=12) (by decide)) (fun _ => Lantern.Proofs.OnTick.write (by decide)) 4 0 96 rfl
    (by rw [r48 0 (by decide) (by decide),r47 0,r46 0 (by decide) (by decide),r45 0,r44 0 (by decide) (by decide),r43 0,r42 0 (by decide) (by decide),r41 0,g0];exact (BitVec.ofNat_add _ 96).symm) (v:=w 22) (bound (i:=22) bank (by decide)) x48
  have b50 := b49.put he (i:=12) (by decide) wr49
  exact ⟨_,
    h50,
    ((((((((p41.join p42).join p43).join p44).join p45).join p46).join p47).join p48).join p49),
    b50,
    (by rw [r49 0, r48 0 (by decide) (by decide), r47 0, r46 0 (by decide) (by decide), r45 0, r44 0 (by decide) (by decide), r43 0, r42 0 (by decide) (by decide), r41 0, g0])⟩

end Lantern.Proofs.ARM64.OnTick
