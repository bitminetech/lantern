import LanternProofs.AddBuilderScan
import LanternProofs.AddBuilderToRegistry
import LanternProofs.ARM64.AddBuilderToRegistry.Branches

namespace Lantern.Proofs.ARM64.AddBuilderToRegistry

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.AddBuilderToRegistry
open Lantern.Proofs.AddBuilderToRegistry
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
    ev e 14,
    ev e 15,
    ev e 16]


theorem runNext (ha : admitted e m a)
    (h : Ready e 14 s) (orig : s.mem.read8 = m)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (a.key))
    (g2 : get s 2 = addr (a.version))
    (g3 : get s 3 = addr (a.recipient))
    (g4 : get s 4 = addr (a.amount))
    (g5 : get s 5 = addr (a.slot))
    (g7 : get s 7 = addr (field a))
    (g8 : get s 8 = addr (pos a idx))
    (g6 : get s 6 = addr (now m a))
    (g9 : get s 9 = addr (n+1)) :
    ∃ t, Ready e 8 t ∧
      Segment e s t (nextLog e a) ∧
      t.mem.read8 = m ∧
      get t 0 = addr (a.state) ∧
      get t 1 = addr (a.key) ∧
      get t 2 = addr (a.version) ∧
      get t 3 = addr (a.recipient) ∧
      get t 4 = addr (a.amount) ∧
      get t 5 = addr (a.slot) ∧
      get t 7 = addr (field a) ∧
      get t 8 = addr (pos a (idx+1)) ∧
      get t 6 = addr (now m a) ∧
      get t 9 = addr (n) := by
  let s14 := s
  have h14 : Ready e 14 s14 := h
  have b14 : s14.mem.read8 = m := orig
  have cpu14 : e.prog.evalInst (immOp .ADD 8 8 0x60) s14 = (put s14 8 (addr (pos a (idx+1)))).advancePC := by
    rw [Lantern.ARM64.ForkDataRoot.addImm,g8];exact congrArg (fun w => (put s14 8 w).advancePC) (nextPos a idx)
  obtain ⟨s15,h15,p14,x14,r14,m14⟩ := register ha h14 (by decide)
    (op:=immOp .ADD 8 8 0x60) rfl rfl rfl 8 (by decide) _ cpu14 [] (Event.mk.injEq .. |>.mpr ⟨h14.pc,h14.sp,rfl,rfl⟩)
  have b15 : s15.mem.read8 = m := by rw [m14];exact b14
  have cpu15 : e.prog.evalInst (immOp .SUB 9 9 0x1) s15 = (put s15 9 (addr (n))).advancePC := by
    have step : e.prog.evalInst (immOp .SUB 9 9 1) s15 = (put s15 9 (get s15 9 - 1)).advancePC := by
      change (put s15 9 (AddWithCarry64 (get s15 9) (~~~1) true).1).advancePC = _
      rw [subResult]
    rw [step,r14 9 (by decide) (by decide),g9,decOne]
  obtain ⟨s16,h16,p15,x15,r15,m15⟩ := register ha h15 (by decide)
    (op:=immOp .SUB 9 9 0x1) rfl rfl rfl 9 (by decide) _ cpu15 [] (Event.mk.injEq .. |>.mpr ⟨h15.pc,h15.sp,rfl,rfl⟩)
  have b16 : s16.mem.read8 = m := by rw [m15];exact b15
  obtain ⟨s17,h17,p16,m16,r16⟩ := back ha h16
  have b17 : s17.mem.read8 = m := by rw [m16];exact b16
  exact ⟨_,
    h17,
    ((p14.join p15).join p16),
    b17,
    (by rw [r16 0, r15 0 (by decide) (by decide), r14 0 (by decide) (by decide), g0]),
    (by rw [r16 1, r15 1 (by decide) (by decide), r14 1 (by decide) (by decide), g1]),
    (by rw [r16 2, r15 2 (by decide) (by decide), r14 2 (by decide) (by decide), g2]),
    (by rw [r16 3, r15 3 (by decide) (by decide), r14 3 (by decide) (by decide), g3]),
    (by rw [r16 4, r15 4 (by decide) (by decide), r14 4 (by decide) (by decide), g4]),
    (by rw [r16 5, r15 5 (by decide) (by decide), r14 5 (by decide) (by decide), g5]),
    (by rw [r16 7, r15 7 (by decide) (by decide), r14 7 (by decide) (by decide), g7]),
    (by rw [r16 8, r15 8 (by decide) (by decide), x14]),
    (by rw [r16 6, r15 6 (by decide) (by decide), r14 6 (by decide) (by decide), g6]),
    (by rw [r16 9, x15])⟩

end Lantern.Proofs.ARM64.AddBuilderToRegistry
