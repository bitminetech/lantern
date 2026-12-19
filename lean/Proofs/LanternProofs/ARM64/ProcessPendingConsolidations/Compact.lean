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
def compactLog (e : Env) (a : Args) : List Event := [
    ev e 52 (rd (queueField a) 8),
    ev e 53]


theorem runCompact (ha : admitted e m a) (he : Entry m a)
    (load : u64At s.mem.read8 (queueField a) = a.pending)
    (h : Ready e 52 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (ticket a idx))
    (g2 : get s 2 = addr (a.count - idx))
    (g3 : get s 3 = addr (a.out))
    (_g4 : get s 4 = addr (following a))
    (g11 : get s 11 = addr (queueField a))
    (_g10 : get s 10 = addr (field a)) :
    ∃ t, Ready e 54 t ∧
      Segment e s t (compactLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (ticket a 0) ∧
      get t 1 = addr (ticket a idx) ∧
      get t 2 = addr (a.count - idx) ∧
      get t 3 = addr (a.out) := by
  let s52 := s
  have h52 : Ready e 52 s52 := h
  have b52 : s52.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s53,h53,p52,x52,r52,m52⟩ := readAt ha h52 (by decide) 8 11 0 (by decide) rfl
    (inRead ha h52 (queueSpan he (off:=0) (by decide)).fit (queueSpan he (off:=0) (by decide)).rd)
    (by rw [g11];exact BitVec.add_zero _) (a.pending) (by rw [b52];exact load)
  have b53 : s53.mem.read8 = s.mem.read8 := by rw [m52]
  have cpu53 : e.prog.evalInst (.addSubShift .W64 .ADD (r 0) (r 0) (r 8) .LSL 0) s53 = (put s53 0 (addr (ticket a 0))).advancePC := by
    change e.prog.evalInst (regOp .ADD (r 0) (r 0) (r 8)) s53 = _
    rw [addRegStep,r52 0 (by decide) (by decide),g0,x52]
    exact congrArg (fun w => (put s53 0 w).advancePC) ((BitVec.ofNat_add (a.state) (a.pending)).symm)
  obtain ⟨s54,h54,p53,x53,r53,m53⟩ := register ha h53 (by decide)
    (op:=.addSubShift .W64 .ADD (r 0) (r 0) (r 8) .LSL 0) rfl rfl rfl 0 (by decide) _ cpu53 [] (Event.mk.injEq .. |>.mpr ⟨h53.pc,h53.sp,rfl,rfl⟩)
  have b54 : s54.mem.read8 = s.mem.read8 := by rw [m53];exact b53
  exact ⟨_,
    h54,
    (p52.join p53),
    b54,
    x53,
    (by rw [r53 1 (by decide) (by decide), r52 1 (by decide) (by decide), g1]),
    (by rw [r53 2 (by decide) (by decide), r52 2 (by decide) (by decide), g2]),
    (by rw [r53 3 (by decide) (by decide), r52 3 (by decide) (by decide), g3])⟩

end Lantern.Proofs.ARM64.ProcessPendingConsolidations
