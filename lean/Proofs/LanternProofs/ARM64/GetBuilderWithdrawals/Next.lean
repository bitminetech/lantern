import LanternProofs.GetBuilderWithdrawals
import LanternProofs.ARM64.GetBuilderWithdrawals.Branches

namespace Lantern.Proofs.ARM64.GetBuilderWithdrawals

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.GetBuilderWithdrawals
open Lantern.Proofs.GetBuilderWithdrawals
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



variable {idx : Nat}

def nextLog (e : Env) (_a : Args) : List Event := [
    ev e 40,
    ev e 41,
    ev e 42,
    ev e 43,
    ev e 44]


theorem runNext (ha : admitted e m a)
    (h : Ready e 40 s) (orig : Bank m a (5 + idx*6+6) s.mem.read8)
    (g0 : get s 0 = addr (source a idx))
    (g1 : get s 1 = addr (a.first + idx))
    (g2 : get s 2 = addr (n+1))
    (g3 : get s 3 = addr (dest a idx)) :
    ∃ t, Ready e 27 t ∧
      Segment e s t (nextLog e a) ∧
      Bank m a (5 + idx*6+6) t.mem.read8 ∧
      get t 0 = addr (source a (idx+1)) ∧
      get t 1 = addr (a.first+(idx+1)) ∧
      get t 2 = addr (n) ∧
      get t 3 = addr (dest a (idx+1)) := by
  let s40 := s
  have h40 : Ready e 40 s40 := h
  have b40 : Bank m a (5 + idx*6+6) s40.mem.read8 := orig
  have cpu40 : e.prog.evalInst (immOp .ADD 0 0 0x28) s40 = (put s40 0 (addr (source a (idx+1)))).advancePC := by
    rw [Lantern.ARM64.ForkDataRoot.addImm,g0];exact congrArg (fun w => (put s40 0 w).advancePC) (nextSource a idx)
  obtain ⟨s41,h41,p40,x40,r40,m40⟩ := register ha h40 (by decide)
    (op:=immOp .ADD 0 0 0x28) rfl rfl rfl 0 (by decide) _ cpu40 [] (Event.mk.injEq .. |>.mpr ⟨h40.pc,h40.sp,rfl,rfl⟩)
  have b41 : Bank m a (5 + idx*6+6) s41.mem.read8 := by rw [m40];exact b40
  have cpu41 : e.prog.evalInst (immOp .ADD 3 3 0x30) s41 = (put s41 3 (addr (dest a (idx+1)))).advancePC := by
    rw [Lantern.ARM64.ForkDataRoot.addImm,r40 3 (by decide) (by decide),g3];exact congrArg (fun w => (put s41 3 w).advancePC) (nextDest a idx)
  obtain ⟨s42,h42,p41,x41,r41,m41⟩ := register ha h41 (by decide)
    (op:=immOp .ADD 3 3 0x30) rfl rfl rfl 3 (by decide) _ cpu41 [] (Event.mk.injEq .. |>.mpr ⟨h41.pc,h41.sp,rfl,rfl⟩)
  have b42 : Bank m a (5 + idx*6+6) s42.mem.read8 := by rw [m41];exact b41
  have cpu42 : e.prog.evalInst (immOp .ADD 1 1 0x1) s42 = (put s42 1 (addr (a.first+(idx+1)))).advancePC := by
    rw [Lantern.ARM64.ForkDataRoot.addImm,r41 1 (by decide) (by decide),r40 1 (by decide) (by decide),g1];exact congrArg (fun w => (put s42 1 w).advancePC) (nextNumber a idx)
  obtain ⟨s43,h43,p42,x42,r42,m42⟩ := register ha h42 (by decide)
    (op:=immOp .ADD 1 1 0x1) rfl rfl rfl 1 (by decide) _ cpu42 [] (Event.mk.injEq .. |>.mpr ⟨h42.pc,h42.sp,rfl,rfl⟩)
  have b43 : Bank m a (5 + idx*6+6) s43.mem.read8 := by rw [m42];exact b42
  have cpu43 : e.prog.evalInst (immOp .SUB 2 2 0x1) s43 = (put s43 2 (addr (n))).advancePC := by
    have step : e.prog.evalInst (immOp .SUB 2 2 1) s43 = (put s43 2 (get s43 2 - 1)).advancePC := by
      change (put s43 2 (AddWithCarry64 (get s43 2) (~~~1) true).1).advancePC = _
      rw [subResult]
    rw [step,r42 2 (by decide) (by decide),r41 2 (by decide) (by decide),r40 2 (by decide) (by decide),g2,AddBuilderToRegistry.decOne]
  obtain ⟨s44,h44,p43,x43,r43,m43⟩ := register ha h43 (by decide)
    (op:=immOp .SUB 2 2 0x1) rfl rfl rfl 2 (by decide) _ cpu43 [] (Event.mk.injEq .. |>.mpr ⟨h43.pc,h43.sp,rfl,rfl⟩)
  have b44 : Bank m a (5 + idx*6+6) s44.mem.read8 := by rw [m43];exact b43
  obtain ⟨s45,h45,p44,m44,r44⟩ := back ha h44
  have b45 : Bank m a (5 + idx*6+6) s45.mem.read8 := by rw [m44];exact b44
  exact ⟨_,
    h45,
    ((((p40.join p41).join p42).join p43).join p44),
    b45,
    (by rw [r44 0, r43 0 (by decide) (by decide), r42 0 (by decide) (by decide), r41 0 (by decide) (by decide), x40]),
    (by rw [r44 1, r43 1 (by decide) (by decide), x42]),
    (by rw [r44 2, x43]),
    (by rw [r44 3, r43 3 (by decide) (by decide), r42 3 (by decide) (by decide), x41])⟩

end Lantern.Proofs.ARM64.GetBuilderWithdrawals
