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
def lowerLog (e : Env) (_a : Args) : List Event := [
    ev e 36]


theorem runLower (ha : admitted e m a) (_he : Entry m a)
    (h : Ready e 36 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (ticket a idx))
    (g2 : get s 2 = addr (a.count - idx))
    (g3 : get s 3 = addr (a.out))
    (g4 : get s 4 = addr (following a))
    (g11 : get s 11 = addr (queueField a))
    (g10 : get s 10 = addr (field a))
    (g7 : get s 7 = addr (cell a (src a idx)))
    (g5 : get s 5 = addr (cell a (dst a idx)))
    (g6 : get s 6 = addr (bal xs (src a idx)))
    (_g8 : get s 8 = addr (effective a idx)) :
    ∃ t, Ready e 37 t ∧
      Segment e s t (lowerLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 1 = addr (ticket a idx) ∧
      get t 2 = addr (a.count - idx) ∧
      get t 3 = addr (a.out) ∧
      get t 4 = addr (following a) ∧
      get t 11 = addr (queueField a) ∧
      get t 10 = addr (field a) ∧
      get t 7 = addr (cell a (src a idx)) ∧
      get t 5 = addr (cell a (dst a idx)) ∧
      get t 6 = addr (bal xs (src a idx)) ∧
      get t 8 = addr (bal xs (src a idx)) := by
  let s36 := s
  have h36 : Ready e 36 s36 := h
  have b36 : s36.mem.read8 = s.mem.read8 := rfl
  have cpu36 : e.prog.evalInst (immOp .ADD 8 6 0x0) s36 = (put s36 8 (addr (bal xs (src a idx)))).advancePC := by
    rw [Lantern.ARM64.ForkDataRoot.addImm,g6];exact congrArg (fun w => (put s36 8 w).advancePC) (BitVec.add_zero _)
  obtain ⟨s37,h37,p36,x36,r36,m36⟩ := register ha h36 (by decide)
    (op:=immOp .ADD 8 6 0x0) rfl rfl rfl 8 (by decide) _ cpu36 [] (Event.mk.injEq .. |>.mpr ⟨h36.pc,h36.sp,rfl,rfl⟩)
  have b37 : s37.mem.read8 = s.mem.read8 := by rw [m36]
  exact ⟨_,
    h37,
    p36,
    b37,
    (by rw [r36 0 (by decide) (by decide), g0]),
    (by rw [r36 1 (by decide) (by decide), g1]),
    (by rw [r36 2 (by decide) (by decide), g2]),
    (by rw [r36 3 (by decide) (by decide), g3]),
    (by rw [r36 4 (by decide) (by decide), g4]),
    (by rw [r36 11 (by decide) (by decide), g11]),
    (by rw [r36 10 (by decide) (by decide), g10]),
    (by rw [r36 7 (by decide) (by decide), g7]),
    (by rw [r36 5 (by decide) (by decide), g5]),
    (by rw [r36 6 (by decide) (by decide), g6]),
    x36⟩

end Lantern.Proofs.ARM64.ProcessPendingConsolidations
