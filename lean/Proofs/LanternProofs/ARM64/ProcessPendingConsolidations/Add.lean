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
def addLog (e : Env) (a : Args) (idx : Nat) : List Event := [
    ev e 37 (rd (cell a (dst a idx)) 8),
    ev e 38,
    ev e 39,
    ev e 40]


theorem runAdd (ha : admitted e m a) (he : Entry m a)
    (read : Progress m a s.mem.read8 xs)
    (hi : idx < a.count)
    (h : Ready e 37 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (ticket a idx))
    (g2 : get s 2 = addr (a.count - idx))
    (g3 : get s 3 = addr (a.out))
    (g4 : get s 4 = addr (following a))
    (g11 : get s 11 = addr (queueField a))
    (g10 : get s 10 = addr (field a))
    (g7 : get s 7 = addr (cell a (src a idx)))
    (g5 : get s 5 = addr (cell a (dst a idx)))
    (g8 : get s 8 = addr (moved a idx xs)) :
    ∃ t, Ready e (if 2^64 ≤ credit a idx xs then 66 else 41) t ∧
      Segment e s t (addLog e a idx) ∧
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
      get t 8 = addr (moved a idx xs) ∧
      get t 6 = addr (credit a idx xs) := by
  let s37 := s
  have h37 : Ready e 37 s37 := h
  have b37 : s37.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s38,h38,p37,x37,r37,m37⟩ := readAt ha h37 (by decide) 6 5 0 (by decide) rfl
    (inRead ha h37 (cellSpan he (he.indices idx hi).2).fit (cellSpan he (he.indices idx hi).2).rd)
    (by rw [g5];exact BitVec.add_zero _) (bal xs (dst a idx)) (by rw [b37];exact read.stored.2 _ (he.indices idx hi).2)
  have b38 : s38.mem.read8 = s.mem.read8 := by rw [m37]
  have cpu38 : e.prog.evalInst (.addSubShift .W64 .ADD (r 6) (r 6) (r 8) .LSL 0) s38 = (put s38 6 (addr (credit a idx xs))).advancePC := by
    change e.prog.evalInst (regOp .ADD (r 6) (r 6) (r 8)) s38 = _
    rw [addRegStep,x37,r37 8 (by decide) (by decide),g8]
    exact congrArg (fun w => (put s38 6 w).advancePC) ((BitVec.ofNat_add (bal xs (dst a idx)) (moved a idx xs)).symm)
  obtain ⟨s39,h39,p38,x38,r38,m38⟩ := register ha h38 (by decide)
    (op:=.addSubShift .W64 .ADD (r 6) (r 6) (r 8) .LSL 0) rfl rfl rfl 6 (by decide) _ cpu38 [] (Event.mk.injEq .. |>.mpr ⟨h38.pc,h38.sp,rfl,rfl⟩)
  have b39 : s39.mem.read8 = s.mem.read8 := by rw [m38];exact b38
  obtain ⟨s40,h40,p39,flags39,m39,r39⟩ := compareStep ha h39 (by decide) 6 8 rfl
  have b40 : s40.mem.read8 = s.mem.read8 := by rw [m39];exact b39
  obtain ⟨s41,h41,p40,m40,r40⟩ := branch ha h40 (by decide) (j:=66) .CC 104
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (2^64 ≤ credit a idx xs)
    (by rw [flags39,subZero,x38,r38 8 (by decide) (by decide),r37 8 (by decide) (by decide),g8];exact carry _ _ _)
  have b41 : s41.mem.read8 = s.mem.read8 := by rw [m40];exact b40
  exact ⟨_,
    h41,
    (((p37.join p38).join p39).join p40),
    b41,
    (by rw [r40 0, r39 0, r38 0 (by decide) (by decide), r37 0 (by decide) (by decide), g0]),
    (by rw [r40 1, r39 1, r38 1 (by decide) (by decide), r37 1 (by decide) (by decide), g1]),
    (by rw [r40 2, r39 2, r38 2 (by decide) (by decide), r37 2 (by decide) (by decide), g2]),
    (by rw [r40 3, r39 3, r38 3 (by decide) (by decide), r37 3 (by decide) (by decide), g3]),
    (by rw [r40 4, r39 4, r38 4 (by decide) (by decide), r37 4 (by decide) (by decide), g4]),
    (by rw [r40 11, r39 11, r38 11 (by decide) (by decide), r37 11 (by decide) (by decide), g11]),
    (by rw [r40 10, r39 10, r38 10 (by decide) (by decide), r37 10 (by decide) (by decide), g10]),
    (by rw [r40 7, r39 7, r38 7 (by decide) (by decide), r37 7 (by decide) (by decide), g7]),
    (by rw [r40 5, r39 5, r38 5 (by decide) (by decide), r37 5 (by decide) (by decide), g5]),
    (by rw [r40 8, r39 8, r38 8 (by decide) (by decide), r37 8 (by decide) (by decide), g8]),
    (by rw [r40 6, r39 6, x38])⟩

end Lantern.Proofs.ARM64.ProcessPendingConsolidations
