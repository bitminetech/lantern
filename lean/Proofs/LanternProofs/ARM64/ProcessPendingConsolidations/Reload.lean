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
def reloadLog (e : Env) (a : Args) (idx : Nat) : List Event := [
    ev e 42 (rd (cell a (src a idx)) 8),
    ev e 43]


theorem runReload (ha : admitted e m a) (he : Entry m a)
    (load : u64At s.mem.read8 (cell a (src a idx)) = bal xs (src a idx))
    (hi : idx < a.count)
    (h : Ready e 42 s)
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
    ∃ t, Ready e 44 t ∧
      Segment e s t (reloadLog e a idx) ∧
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
      get t 6 = addr (debit a idx xs) := by
  let s42 := s
  have h42 : Ready e 42 s42 := h
  have b42 : s42.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s43,h43,p42,x42,r42,m42⟩ := readAt ha h42 (by decide) 6 7 0 (by decide) rfl
    (inRead ha h42 (cellSpan he (he.indices idx hi).1).fit (cellSpan he (he.indices idx hi).1).rd)
    (by rw [g7];exact BitVec.add_zero _) (bal xs (src a idx)) (by rw [b42];exact load)
  have b43 : s43.mem.read8 = s.mem.read8 := by rw [m42]
  have cpu43 : e.prog.evalInst (.addSubShift .W64 .SUB (r 6) (r 6) (r 8) .LSL 0) s43 = (put s43 6 (addr (debit a idx xs))).advancePC := by
    change e.prog.evalInst (regOp .SUB (r 6) (r 6) (r 8)) s43 = _
    rw [subRegStep,x42,r42 8 (by decide) (by decide),g8,addrDiff (movedLe ..)];rfl
  obtain ⟨s44,h44,p43,x43,r43,m43⟩ := register ha h43 (by decide)
    (op:=.addSubShift .W64 .SUB (r 6) (r 6) (r 8) .LSL 0) rfl rfl rfl 6 (by decide) _ cpu43 [] (Event.mk.injEq .. |>.mpr ⟨h43.pc,h43.sp,rfl,rfl⟩)
  have b44 : s44.mem.read8 = s.mem.read8 := by rw [m43];exact b43
  exact ⟨_,
    h44,
    (p42.join p43),
    b44,
    (by rw [r43 0 (by decide) (by decide), r42 0 (by decide) (by decide), g0]),
    (by rw [r43 1 (by decide) (by decide), r42 1 (by decide) (by decide), g1]),
    (by rw [r43 2 (by decide) (by decide), r42 2 (by decide) (by decide), g2]),
    (by rw [r43 3 (by decide) (by decide), r42 3 (by decide) (by decide), g3]),
    (by rw [r43 4 (by decide) (by decide), r42 4 (by decide) (by decide), g4]),
    (by rw [r43 11 (by decide) (by decide), r42 11 (by decide) (by decide), g11]),
    (by rw [r43 10 (by decide) (by decide), r42 10 (by decide) (by decide), g10]),
    (by rw [r43 7 (by decide) (by decide), r42 7 (by decide) (by decide), g7]),
    (by rw [r43 5 (by decide) (by decide), r42 5 (by decide) (by decide), g5]),
    (by rw [r43 8 (by decide) (by decide), r42 8 (by decide) (by decide), g8]),
    x43⟩

end Lantern.Proofs.ARM64.ProcessPendingConsolidations
