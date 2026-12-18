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
def divideLog (e : Env) (a : Args) := [ev e 8, ev e 9, ev e 10, ev e 11, ev e 12 (wr (loc a 0) 8), ev e 13 (wr (loc a 1) 8), ev e 14, ev e 15]

theorem runDivide (ha : admitted e m a) (he : Entry m a) (w : Words)
    (orig : w = initial m a)
    (h : Ready e 8 s) (bank : Bank m a s.mem.read8 (w))
    (newer : w 2 ≤ w 53) (older : w 2 ≤ w 1)
    (g0 : get s 0 = addr a.store)
    (g2 : get s 2 = addr a.verdict)
    (g3 : get s 3 = addr (w 53))
    (g4 : get s 4 = addr (w 2))
    (g5 : get s 5 = addr (w 1))
    (g6 : get s 6 = addr (w 52)) :
    ∃ t, Ready e (if curr w ≤ prev w then 50 else 16) t ∧
      Segment e s t (divideLog e a) ∧
      Bank m a t.mem.read8 (timed w) ∧
      get t 0 = addr a.store ∧
      get t 5 = addr (prev w) ∧
      get t 7 = addr (curr w) := by
  let s8 := s
  have h8 : Ready e 8 s8 := h
  have dur : addr (w 52) ≠ 0#64 := by rw [orig]; exact nz he
  have b8 : Bank m a s8.mem.read8 (w) := bank
  have cpu8 : e.prog.evalInst (.addSubShift .W64 .SUB (r 7) (r 3) (r 4) .LSL 0) s8 = (put s8 7 (addr (w 53 - w 2))).advancePC := by
    change e.prog.evalInst (regOp .SUB (r 7) (r 3) (r 4)) s8 = _
    rw [subRegStep,g3,g4,addrDiff newer]
  obtain ⟨s9,h9,p8,x8,r8,m8⟩ := register ha h8 (by decide)
    (op:=.addSubShift .W64 .SUB (r 7) (r 3) (r 4) .LSL 0) rfl rfl rfl 7 (by decide) _ cpu8 [] (Event.mk.injEq .. |>.mpr ⟨h8.pc,h8.sp,rfl,rfl⟩)
  have b9 : Bank m a s9.mem.read8 (w) := by rw [m8]; exact b8
  have cpu9 : e.prog.evalInst (.addSubShift .W64 .SUB (r 5) (r 5) (r 4) .LSL 0) s9 = (put s9 5 (addr (w 1 - w 2))).advancePC := by
    change e.prog.evalInst (regOp .SUB (r 5) (r 5) (r 4)) s9 = _
    rw [subRegStep,r8 5 (by decide) (by decide),g5,r8 4 (by decide) (by decide),g4,addrDiff older]
  obtain ⟨s10,h10,p9,x9,r9,m9⟩ := register ha h9 (by decide)
    (op:=.addSubShift .W64 .SUB (r 5) (r 5) (r 4) .LSL 0) rfl rfl rfl 5 (by decide) _ cpu9 [] (Event.mk.injEq .. |>.mpr ⟨h9.pc,h9.sp,rfl,rfl⟩)
  have b10 : Bank m a s10.mem.read8 (w) := by rw [m9]; exact b9
  have cpu10 : e.prog.evalInst (.dataProc2 .W64 .UDIV (r 7) (r 7) (r 6)) s10 = (put s10 7 (addr (curr w))).advancePC := by
    change (put s10 7 (if get s10 6 == 0#64 then 0#64 else get s10 7 / get s10 6)).advancePC = _
    rw [r9 6 (by decide) (by decide),r8 6 (by decide) (by decide),g6,beq_eq_false_iff_ne.mpr dur,ite_eq_right (by decide),r9 7 (by decide) (by decide),x8,
      divAddr (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (bound (i:=53) bank (by decide))) (bound (i:=52) bank (by decide))]
    rfl
  obtain ⟨s11,h11,p10,x10,r10,m10⟩ := register ha h10 (by decide)
    (op:=.dataProc2 .W64 .UDIV (r 7) (r 7) (r 6)) rfl rfl rfl 7 (by decide) _ cpu10 [] (Event.mk.injEq .. |>.mpr ⟨h10.pc,h10.sp,rfl,rfl⟩)
  have b11 : Bank m a s11.mem.read8 (w) := by rw [m10]; exact b10
  have cpu11 : e.prog.evalInst (.dataProc2 .W64 .UDIV (r 5) (r 5) (r 6)) s11 = (put s11 5 (addr (prev w))).advancePC := by
    change (put s11 5 (if get s11 6 == 0#64 then 0#64 else get s11 5 / get s11 6)).advancePC = _
    rw [r10 6 (by decide) (by decide),r9 6 (by decide) (by decide),r8 6 (by decide) (by decide),g6,beq_eq_false_iff_ne.mpr dur,ite_eq_right (by decide),r10 5 (by decide) (by decide),x9,
      divAddr (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (bound (i:=1) bank (by decide))) (bound (i:=52) bank (by decide))]
    rfl
  obtain ⟨s12,h12,p11,x11,r11,m11⟩ := register ha h11 (by decide)
    (op:=.dataProc2 .W64 .UDIV (r 5) (r 5) (r 6)) rfl rfl rfl 5 (by decide) _ cpu11 [] (Event.mk.injEq .. |>.mpr ⟨h11.pc,h11.sp,rfl,rfl⟩)
  have b12 : Bank m a s12.mem.read8 (w) := by rw [m11]; exact b11
  obtain ⟨s13,h13,p12,wr12,r12⟩ := publish ha h12 (by decide)
    (fit he (i:=0) (by decide)) (fun _ => Lantern.Proofs.OnTick.write (by decide)) 31 2 0 rfl
    (by rw [r11 2 (by decide) (by decide),r10 2 (by decide) (by decide),r9 2 (by decide) (by decide),r8 2 (by decide) (by decide),g2];exact BitVec.add_zero _) (v:=0) (by decide) rfl
  have b13 := b12.put he (i:=0) (by decide) wr12
  obtain ⟨s14,h14,p13,wr13,r13⟩ := publish ha h13 (by decide)
    (fit he (i:=1) (by decide)) (fun _ => Lantern.Proofs.OnTick.write (by decide)) 3 0 8 rfl
    (by rw [r12 0,r11 0 (by decide) (by decide),r10 0 (by decide) (by decide),r9 0 (by decide) (by decide),r8 0 (by decide) (by decide),g0];exact (BitVec.ofNat_add _ 8).symm) (v:=w 53) (bound (i:=53) bank (by decide)) (by rw [r12 3, r11 3 (by decide) (by decide), r10 3 (by decide) (by decide), r9 3 (by decide) (by decide), r8 3 (by decide) (by decide), g3]; rfl)
  have b14 := b13.put he (i:=1) (by decide) wr13
  obtain ⟨s16,h16,p14,m14,r14⟩ := jump ha h14 (by decide) 5 7 rfl .CS 140 50
    (by rw [atPC,BitVec.add_assoc];rfl) rfl (curr w ≤ prev w)
    (by rw [r13 5,r12 5,x11,r13 7,r12 7,r11 7 (by decide) (by decide),x10,val (show prev w < 2^64 by rw [orig]; exact prevSmall m a),val (show curr w < 2^64 by rw [orig]; exact currSmall m a)];rfl) (by decide)
  have b16 : Bank m a s16.mem.read8 (set (set (w) 0 0) 1 (w 53)) := by rw [m14]; exact b14
  exact ⟨_,
    h16,
    ((((((p8.join p9).join p10).join p11).join p12).join p13).join p14),
    b16,
    (by rw [r14 0, r13 0, r12 0, r11 0 (by decide) (by decide), r10 0 (by decide) (by decide), r9 0 (by decide) (by decide), r8 0 (by decide) (by decide), g0]),
    (by rw [r14 5, r13 5, r12 5, x11]),
    (by rw [r14 7, r13 7, r12 7, r11 7 (by decide) (by decide), x10])⟩

end Lantern.Proofs.ARM64.OnTick
