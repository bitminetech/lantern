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
def nextLog (e : Env) (_a : Args) : List Event := [
    ev e 45,
    ev e 46,
    ev e 47]


theorem runNext (ha : admitted e m a) (_he : Entry m a)
    (hi : idx < a.count)
    (h : Ready e 45 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (ticket a idx))
    (g2 : get s 2 = addr (a.count - idx))
    (g3 : get s 3 = addr (a.out))
    (g4 : get s 4 = addr (following a))
    (g11 : get s 11 = addr (queueField a))
    (g10 : get s 10 = addr (field a)) :
    ∃ t, Ready e 12 t ∧
      Segment e s t (nextLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 1 = addr (ticket a (idx+1)) ∧
      get t 2 = addr (a.count-(idx+1)) ∧
      get t 3 = addr (a.out) ∧
      get t 4 = addr (following a) ∧
      get t 11 = addr (queueField a) ∧
      get t 10 = addr (field a) := by
  let s45 := s
  have h45 : Ready e 45 s45 := h
  have b45 : s45.mem.read8 = s.mem.read8 := rfl
  have cpu45 : e.prog.evalInst (immOp .ADD 1 1 0x10) s45 = (put s45 1 (addr (ticket a (idx+1)))).advancePC := by
    rw [Lantern.ARM64.ForkDataRoot.addImm,g1];exact congrArg (fun w => (put s45 1 w).advancePC) (ticketNext a idx)
  obtain ⟨s46,h46,p45,x45,r45,m45⟩ := register ha h45 (by decide)
    (op:=immOp .ADD 1 1 0x10) rfl rfl rfl 1 (by decide) _ cpu45 [] (Event.mk.injEq .. |>.mpr ⟨h45.pc,h45.sp,rfl,rfl⟩)
  have b46 : s46.mem.read8 = s.mem.read8 := by rw [m45]
  have cpu46 : e.prog.evalInst (immOp .SUB 2 2 0x1) s46 = (put s46 2 (addr (a.count-(idx+1)))).advancePC := by
    have step : e.prog.evalInst (immOp .SUB 2 2 1) s46 = (put s46 2 (get s46 2 - 1)).advancePC := by
      change (put s46 2 (AddWithCarry64 (get s46 2) (~~~1) true).1).advancePC = _
      rw [subResult]
    rw [step,r45 2 (by decide) (by decide),g2,decLeft hi]
  obtain ⟨s47,h47,p46,x46,r46,m46⟩ := register ha h46 (by decide)
    (op:=immOp .SUB 2 2 0x1) rfl rfl rfl 2 (by decide) _ cpu46 [] (Event.mk.injEq .. |>.mpr ⟨h46.pc,h46.sp,rfl,rfl⟩)
  have b47 : s47.mem.read8 = s.mem.read8 := by rw [m46];exact b46
  obtain ⟨s48,h48,p47,m47,r47⟩ := back47 ha h47
  have b48 : s48.mem.read8 = s.mem.read8 := by rw [m47];exact b47
  exact ⟨_,
    h48,
    ((p45.join p46).join p47),
    b48,
    (by rw [r47 0, r46 0 (by decide) (by decide), r45 0 (by decide) (by decide), g0]),
    (by rw [r47 1, r46 1 (by decide) (by decide), x45]),
    (by rw [r47 2, x46]),
    (by rw [r47 3, r46 3 (by decide) (by decide), r45 3 (by decide) (by decide), g3]),
    (by rw [r47 4, r46 4 (by decide) (by decide), r45 4 (by decide) (by decide), g4]),
    (by rw [r47 11, r46 11 (by decide) (by decide), r45 11 (by decide) (by decide), g11]),
    (by rw [r47 10, r46 10 (by decide) (by decide), r45 10 (by decide) (by decide), g10])⟩

end Lantern.Proofs.ARM64.ProcessPendingConsolidations
