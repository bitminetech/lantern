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
def justcopyLog (e : Env) (a : Args) := [ev e 28 (wr (loc a 3) 8), ev e 29 (rd (loc a 14) 8), ev e 30 (wr (loc a 4) 8), ev e 31 (rd (loc a 15) 8), ev e 32 (wr (loc a 5) 8), ev e 33 (rd (loc a 16) 8), ev e 34 (wr (loc a 6) 8), ev e 35 (rd (loc a 17) 8), ev e 36 (wr (loc a 7) 8)]

theorem runJustCopy (ha : admitted e m a) (he : Entry m a) (w : Words)
    (h : Ready e 28 s) (bank : Bank m a s.mem.read8 (w))
    (g0 : get s 0 = addr a.store)
    (g4 : get s 4 = addr (w 13)) :
    ∃ t, Ready e 37 t ∧
      Segment e s t (justcopyLog e a) ∧
      Bank m a t.mem.read8 (copy w 3) ∧
      get t 0 = addr a.store := by
  let s28 := s
  have h28 : Ready e 28 s28 := h
  have b28 : Bank m a s28.mem.read8 (w) := bank
  obtain ⟨s29,h29,p28,wr28,r28⟩ := publish ha h28 (by decide)
    (fit he (i:=3) (by decide)) (fun _ => Lantern.Proofs.OnTick.write (by decide)) 4 0 24 rfl
    (by rw [g0];exact (BitVec.ofNat_add _ 24).symm) (v:=w 13) (bound (i:=13) bank (by decide)) g4
  have b29 := b28.put he (i:=3) (by decide) wr28
  obtain ⟨s30,h30,p29,x29,r29,m29⟩ := readAt ha h29 (by decide) 4 0 112 (by decide) rfl
    (inRead ha h29 (fit he (i:=14) (by decide)) (fun _ => Lantern.Proofs.OnTick.read he (by decide)))
    (by rw [r28 0,g0];exact (BitVec.ofNat_add _ 112).symm) (w 14) (b29.value 14 (by decide))
  have b30 : Bank m a s30.mem.read8 (set (w) 3 (w 13)) := by rw [m29]; exact b29
  obtain ⟨s31,h31,p30,wr30,r30⟩ := publish ha h30 (by decide)
    (fit he (i:=4) (by decide)) (fun _ => Lantern.Proofs.OnTick.write (by decide)) 4 0 32 rfl
    (by rw [r29 0 (by decide) (by decide),r28 0,g0];exact (BitVec.ofNat_add _ 32).symm) (v:=w 14) (bound (i:=14) bank (by decide)) x29
  have b31 := b30.put he (i:=4) (by decide) wr30
  obtain ⟨s32,h32,p31,x31,r31,m31⟩ := readAt ha h31 (by decide) 4 0 120 (by decide) rfl
    (inRead ha h31 (fit he (i:=15) (by decide)) (fun _ => Lantern.Proofs.OnTick.read he (by decide)))
    (by rw [r30 0,r29 0 (by decide) (by decide),r28 0,g0];exact (BitVec.ofNat_add _ 120).symm) (w 15) (b31.value 15 (by decide))
  have b32 : Bank m a s32.mem.read8 (set (set (w) 3 (w 13)) 4 (w 14)) := by rw [m31]; exact b31
  obtain ⟨s33,h33,p32,wr32,r32⟩ := publish ha h32 (by decide)
    (fit he (i:=5) (by decide)) (fun _ => Lantern.Proofs.OnTick.write (by decide)) 4 0 40 rfl
    (by rw [r31 0 (by decide) (by decide),r30 0,r29 0 (by decide) (by decide),r28 0,g0];exact (BitVec.ofNat_add _ 40).symm) (v:=w 15) (bound (i:=15) bank (by decide)) x31
  have b33 := b32.put he (i:=5) (by decide) wr32
  obtain ⟨s34,h34,p33,x33,r33,m33⟩ := readAt ha h33 (by decide) 4 0 128 (by decide) rfl
    (inRead ha h33 (fit he (i:=16) (by decide)) (fun _ => Lantern.Proofs.OnTick.read he (by decide)))
    (by rw [r32 0,r31 0 (by decide) (by decide),r30 0,r29 0 (by decide) (by decide),r28 0,g0];exact (BitVec.ofNat_add _ 128).symm) (w 16) (b33.value 16 (by decide))
  have b34 : Bank m a s34.mem.read8 (set (set (set (w) 3 (w 13)) 4 (w 14)) 5 (w 15)) := by rw [m33]; exact b33
  obtain ⟨s35,h35,p34,wr34,r34⟩ := publish ha h34 (by decide)
    (fit he (i:=6) (by decide)) (fun _ => Lantern.Proofs.OnTick.write (by decide)) 4 0 48 rfl
    (by rw [r33 0 (by decide) (by decide),r32 0,r31 0 (by decide) (by decide),r30 0,r29 0 (by decide) (by decide),r28 0,g0];exact (BitVec.ofNat_add _ 48).symm) (v:=w 16) (bound (i:=16) bank (by decide)) x33
  have b35 := b34.put he (i:=6) (by decide) wr34
  obtain ⟨s36,h36,p35,x35,r35,m35⟩ := readAt ha h35 (by decide) 4 0 136 (by decide) rfl
    (inRead ha h35 (fit he (i:=17) (by decide)) (fun _ => Lantern.Proofs.OnTick.read he (by decide)))
    (by rw [r34 0,r33 0 (by decide) (by decide),r32 0,r31 0 (by decide) (by decide),r30 0,r29 0 (by decide) (by decide),r28 0,g0];exact (BitVec.ofNat_add _ 136).symm) (w 17) (b35.value 17 (by decide))
  have b36 : Bank m a s36.mem.read8 (set (set (set (set (w) 3 (w 13)) 4 (w 14)) 5 (w 15)) 6 (w 16)) := by rw [m35]; exact b35
  obtain ⟨s37,h37,p36,wr36,r36⟩ := publish ha h36 (by decide)
    (fit he (i:=7) (by decide)) (fun _ => Lantern.Proofs.OnTick.write (by decide)) 4 0 56 rfl
    (by rw [r35 0 (by decide) (by decide),r34 0,r33 0 (by decide) (by decide),r32 0,r31 0 (by decide) (by decide),r30 0,r29 0 (by decide) (by decide),r28 0,g0];exact (BitVec.ofNat_add _ 56).symm) (v:=w 17) (bound (i:=17) bank (by decide)) x35
  have b37 := b36.put he (i:=7) (by decide) wr36
  exact ⟨_,
    h37,
    ((((((((p28.join p29).join p30).join p31).join p32).join p33).join p34).join p35).join p36),
    b37,
    (by rw [r36 0, r35 0 (by decide) (by decide), r34 0, r33 0 (by decide) (by decide), r32 0, r31 0 (by decide) (by decide), r30 0, r29 0 (by decide) (by decide), r28 0, g0])⟩

end Lantern.Proofs.ARM64.OnTick
