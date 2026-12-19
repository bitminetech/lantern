import LanternProofs.ConsolidationsArithmetic
import LanternProofs.ConsolidationsFold
import LanternProofs.ARM64.ProcessPendingConsolidations.Branches

namespace Lantern.Proofs.ARM64.ProcessPendingConsolidations

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.ProcessPendingConsolidations
open Lantern.Proofs.ProcessPendingConsolidations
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


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)

variable {xs : Array UInt64}
variable {j : Nat}
def bumpLog (e : Env) (_a : Args) : List Event := [
    ev e 59,
    ev e 60,
    ev e 61,
    ev e 62]


theorem runBump (ha : admitted e m a) (_he : Entry m a)
    (hi : idx < a.count)
    (h : Ready e 59 s)
    (g0 : get s 0 = addr (ticket a j))
    (g1 : get s 1 = addr (ticket a idx))
    (g2 : get s 2 = addr (a.count - idx))
    (g3 : get s 3 = addr (a.out)) :
    ∃ t, Ready e 54 t ∧
      Segment e s t (bumpLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (ticket a (j+1)) ∧
      get t 1 = addr (ticket a (idx+1)) ∧
      get t 2 = addr (a.count-(idx+1)) ∧
      get t 3 = addr (a.out) := by
  let s59 := s
  have h59 : Ready e 59 s59 := h
  have b59 : s59.mem.read8 = s.mem.read8 := rfl
  have cpu59 : e.prog.evalInst (immOp .ADD 1 1 0x10) s59 = (put s59 1 (addr (ticket a (idx+1)))).advancePC := by
    rw [Lantern.ARM64.ForkDataRoot.addImm,g1];exact congrArg (fun w => (put s59 1 w).advancePC) (ticketNext a idx)
  obtain ⟨s60,h60,p59,x59,r59,m59⟩ := register ha h59 (by decide)
    (op:=immOp .ADD 1 1 0x10) rfl rfl rfl 1 (by decide) _ cpu59 [] (Event.mk.injEq .. |>.mpr ⟨h59.pc,h59.sp,rfl,rfl⟩)
  have b60 : s60.mem.read8 = s.mem.read8 := by rw [m59]
  have cpu60 : e.prog.evalInst (immOp .ADD 0 0 0x10) s60 = (put s60 0 (addr (ticket a (j+1)))).advancePC := by
    rw [Lantern.ARM64.ForkDataRoot.addImm,r59 0 (by decide) (by decide),g0];exact congrArg (fun w => (put s60 0 w).advancePC) (ticketNext a j)
  obtain ⟨s61,h61,p60,x60,r60,m60⟩ := register ha h60 (by decide)
    (op:=immOp .ADD 0 0 0x10) rfl rfl rfl 0 (by decide) _ cpu60 [] (Event.mk.injEq .. |>.mpr ⟨h60.pc,h60.sp,rfl,rfl⟩)
  have b61 : s61.mem.read8 = s.mem.read8 := by rw [m60];exact b60
  have cpu61 : e.prog.evalInst (immOp .SUB 2 2 0x1) s61 = (put s61 2 (addr (a.count-(idx+1)))).advancePC := by
    have step : e.prog.evalInst (immOp .SUB 2 2 1) s61 = (put s61 2 (get s61 2 - 1)).advancePC := by
      change (put s61 2 (AddWithCarry64 (get s61 2) (~~~1) true).1).advancePC = _
      rw [subResult]
    rw [step,r60 2 (by decide) (by decide),r59 2 (by decide) (by decide),g2,decLeft hi]
  obtain ⟨s62,h62,p61,x61,r61,m61⟩ := register ha h61 (by decide)
    (op:=immOp .SUB 2 2 0x1) rfl rfl rfl 2 (by decide) _ cpu61 [] (Event.mk.injEq .. |>.mpr ⟨h61.pc,h61.sp,rfl,rfl⟩)
  have b62 : s62.mem.read8 = s.mem.read8 := by rw [m61];exact b61
  obtain ⟨s63,h63,p62,m62,r62⟩ := back62 ha h62
  have b63 : s63.mem.read8 = s.mem.read8 := by rw [m62];exact b62
  exact ⟨_,
    h63,
    (((p59.join p60).join p61).join p62),
    b63,
    (by rw [r62 0, r61 0 (by decide) (by decide), x60]),
    (by rw [r62 1, r61 1 (by decide) (by decide), r60 1 (by decide) (by decide), x59]),
    (by rw [r62 2, x61]),
    (by rw [r62 3, r61 3 (by decide) (by decide), r60 3 (by decide) (by decide), r59 3 (by decide) (by decide), g3])⟩

end Lantern.Proofs.ARM64.ProcessPendingConsolidations
