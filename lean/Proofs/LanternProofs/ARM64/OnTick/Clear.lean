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
def clearLog (e : Env) (a : Args) := [ev e 16 (wr (loc a 23) 8), ev e 17 (wr (loc a 24) 8), ev e 18 (wr (loc a 25) 8), ev e 19 (wr (loc a 26) 8), ev e 20, ev e 21, ev e 22, ev e 23]

theorem runClear (ha : admitted e m a) (he : Entry m a) (w : Words)
    (orig : w = initial m a)
    (h : Ready e 16 s) (bank : Bank m a s.mem.read8 (timed w))
    (g0 : get s 0 = addr a.store)
    (g5 : get s 5 = addr (prev w))
    (g7 : get s 7 = addr (curr w)) :
    ∃ t, Ready e (if curr w / slotsPerEpoch a.preset ≤ prev w / slotsPerEpoch a.preset then 50 else 24) t ∧
      Segment e s t (clearLog e a) ∧
      Bank m a t.mem.read8 (reset (timed w)) ∧
      get t 0 = addr a.store := by
  let s16 := s
  have h16 : Ready e 16 s16 := h
  have b16 : Bank m a s16.mem.read8 (timed w) := bank
  obtain ⟨s17,h17,p16,wr16,r16⟩ := publish ha h16 (by decide)
    (fit he (i:=23) (by decide)) (fun _ => Lantern.Proofs.OnTick.write (by decide)) 31 0 184 rfl
    (by rw [g0];exact (BitVec.ofNat_add _ 184).symm) (v:=0) (by decide) rfl
  have b17 := b16.put he (i:=23) (by decide) wr16
  obtain ⟨s18,h18,p17,wr17,r17⟩ := publish ha h17 (by decide)
    (fit he (i:=24) (by decide)) (fun _ => Lantern.Proofs.OnTick.write (by decide)) 31 0 192 rfl
    (by rw [r16 0,g0];exact (BitVec.ofNat_add _ 192).symm) (v:=0) (by decide) rfl
  have b18 := b17.put he (i:=24) (by decide) wr17
  obtain ⟨s19,h19,p18,wr18,r18⟩ := publish ha h18 (by decide)
    (fit he (i:=25) (by decide)) (fun _ => Lantern.Proofs.OnTick.write (by decide)) 31 0 200 rfl
    (by rw [r17 0,r16 0,g0];exact (BitVec.ofNat_add _ 200).symm) (v:=0) (by decide) rfl
  have b19 := b18.put he (i:=25) (by decide) wr18
  obtain ⟨s20,h20,p19,wr19,r19⟩ := publish ha h19 (by decide)
    (fit he (i:=26) (by decide)) (fun _ => Lantern.Proofs.OnTick.write (by decide)) 31 0 208 rfl
    (by rw [r18 0,r17 0,r16 0,g0];exact (BitVec.ofNat_add _ 208).symm) (v:=0) (by decide) rfl
  have b20 := b19.put he (i:=26) (by decide) wr19
  have cpu20 : e.prog.evalInst (.bitfield .W64 .UBFM (r 5) (r 5) (ComputeEpochAtSlot.log2SlotsPerEpoch a.preset) 63) s20 = (put s20 5 (addr (prev w / slotsPerEpoch a.preset))).advancePC := by
    rw [shiftSlot,r19 5,r18 5,r17 5,r16 5,g5,shiftAddr a.preset (show prev w < 2^64 by rw [orig]; exact prevSmall m a)]
  obtain ⟨s21,h21,p20,x20,r20,m20⟩ := register ha h20 (by decide)
    (op:=.bitfield .W64 .UBFM (r 5) (r 5) (ComputeEpochAtSlot.log2SlotsPerEpoch a.preset) 63) rfl rfl rfl 5 (by decide) _ cpu20 [] (Event.mk.injEq .. |>.mpr ⟨h20.pc,h20.sp,rfl,rfl⟩)
  have b21 : Bank m a s21.mem.read8 (set (set (set (set (timed w) 23 0) 24 0) 25 0) 26 0) := by rw [m20]; exact b20
  have cpu21 : e.prog.evalInst (.bitfield .W64 .UBFM (r 7) (r 7) (ComputeEpochAtSlot.log2SlotsPerEpoch a.preset) 63) s21 = (put s21 7 (addr (curr w / slotsPerEpoch a.preset))).advancePC := by
    rw [shiftSlot,r20 7 (by decide) (by decide),r19 7,r18 7,r17 7,r16 7,g7,shiftAddr a.preset (show curr w < 2^64 by rw [orig]; exact currSmall m a)]
  obtain ⟨s22,h22,p21,x21,r21,m21⟩ := register ha h21 (by decide)
    (op:=.bitfield .W64 .UBFM (r 7) (r 7) (ComputeEpochAtSlot.log2SlotsPerEpoch a.preset) 63) rfl rfl rfl 7 (by decide) _ cpu21 [] (Event.mk.injEq .. |>.mpr ⟨h21.pc,h21.sp,rfl,rfl⟩)
  have b22 : Bank m a s22.mem.read8 (set (set (set (set (timed w) 23 0) 24 0) 25 0) 26 0) := by rw [m21]; exact b21
  obtain ⟨s24,h24,p22,m22,r22⟩ := jump ha h22 (by decide) 5 7 rfl .CS 108 50
    (by rw [atPC,BitVec.add_assoc];rfl) rfl (curr w / slotsPerEpoch a.preset ≤ prev w / slotsPerEpoch a.preset)
    (by rw [r21 5 (by decide) (by decide),x20,x21,val (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (show prev w < 2^64 by rw [orig]; exact prevSmall m a)),val (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (show curr w < 2^64 by rw [orig]; exact currSmall m a))];rfl) (by decide)
  have b24 : Bank m a s24.mem.read8 (set (set (set (set (timed w) 23 0) 24 0) 25 0) 26 0) := by rw [m22]; exact b22
  exact ⟨_,
    h24,
    ((((((p16.join p17).join p18).join p19).join p20).join p21).join p22),
    b24,
    (by rw [r22 0, r21 0 (by decide) (by decide), r20 0 (by decide) (by decide), r19 0, r18 0, r17 0, r16 0, g0])⟩

end Lantern.Proofs.ARM64.OnTick
