import LanternProofs.BuilderPaymentsArithmetic
import LanternProofs.BuilderPaymentsRotation
import LanternProofs.ARM64.ProcessBuilderPendingPayments.Branches

namespace Lantern.Proofs.ARM64.ProcessBuilderPendingPayments

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.ProcessBuilderPendingPayments
open Lantern.Proofs.ProcessBuilderPendingPayments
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

variable {acc : Nat}
def bumpLog (e : Env) (_a : Args) : List Event := [
    ev e 72,
    ev e 73,
    ev e 74]


theorem runBump (ha : admitted e m a) (_he : Entry m a)
    (hi : idx < slots a)
    (h : Ready e 72 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (pay a (7 * idx)))
    (g2 : get s 2 = addr (slots a - idx))
    (g3 : get s 3 = addr (a.out))
    (g4 : get s 4 = addr (quorum a))
    (g5 : get s 5 = addr (entryAt a (a.count+k)))
    (g6 : get s 6 = addr (a.count+k))
    (g11 : get s 11 = addr (header a)) :
    ∃ t, Ready e (if idx+1 < slots a then 57 else 75) t ∧
      Segment e s t (bumpLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 1 = addr (pay a (7*(idx+1))) ∧
      get t 2 = addr (slots a-(idx+1)) ∧
      get t 3 = addr (a.out) ∧
      get t 4 = addr (quorum a) ∧
      get t 5 = addr (entryAt a (a.count+k)) ∧
      get t 6 = addr (a.count+k) ∧
      get t 11 = addr (header a) := by
  let s72 := s
  have h72 : Ready e 72 s72 := h
  have b72 : s72.mem.read8 = s.mem.read8 := rfl
  have cpu72 : e.prog.evalInst (immOp .ADD 1 1 0x38) s72 = (put s72 1 (addr (pay a (7*(idx+1))))).advancePC := by
    rw [Lantern.ARM64.ForkDataRoot.addImm,g1];exact congrArg (fun w => (put s72 1 w).advancePC) (plusAddr (pay a (7 * idx)) (56) (pay a (7*(idx+1))) (by unfold pay;omega))
  obtain ⟨s73,h73,p72,x72,r72,m72⟩ := register ha h72 (by decide)
    (op:=immOp .ADD 1 1 0x38) rfl rfl rfl 1 (by decide) _ cpu72 [] (Event.mk.injEq .. |>.mpr ⟨h72.pc,h72.sp,rfl,rfl⟩)
  have b73 : s73.mem.read8 = s.mem.read8 := by rw [m72]
  have cpu73 : e.prog.evalInst (immOp .SUB 2 2 0x1) s73 = (put s73 2 (addr (slots a-(idx+1)))).advancePC := by
    have step : e.prog.evalInst (immOp .SUB 2 2 1) s73 = (put s73 2 (get s73 2 - 1)).advancePC := by
      change (put s73 2 (AddWithCarry64 (get s73 2) (~~~1) true).1).advancePC = _
      rw [subResult]
    rw [step,r72 2 (by decide) (by decide),g2,decLeft hi]
  obtain ⟨s74,h74,p73,x73,r73,m73⟩ := register ha h73 (by decide)
    (op:=immOp .SUB 2 2 0x1) rfl rfl rfl 2 (by decide) _ cpu73 [] (Event.mk.injEq .. |>.mpr ⟨h73.pc,h73.sp,rfl,rfl⟩)
  have b74 : s74.mem.read8 = s.mem.read8 := by rw [m73];exact b73
  obtain ⟨s75,h75,p74,m74,r74⟩ := cbnz ha h74 (by decide) (j:=57) 2 (-68)
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (idx+1 < slots a)
    (by rw [x73];exact nonzero hi (by have := slotBounds a;omega))
  have b75 : s75.mem.read8 = s.mem.read8 := by rw [m74];exact b74
  exact ⟨_,
    h75,
    ((p72.join p73).join p74),
    b75,
    (by rw [r74 0, r73 0 (by decide) (by decide), r72 0 (by decide) (by decide), g0]),
    (by rw [r74 1, r73 1 (by decide) (by decide), x72]),
    (by rw [r74 2, x73]),
    (by rw [r74 3, r73 3 (by decide) (by decide), r72 3 (by decide) (by decide), g3]),
    (by rw [r74 4, r73 4 (by decide) (by decide), r72 4 (by decide) (by decide), g4]),
    (by rw [r74 5, r73 5 (by decide) (by decide), r72 5 (by decide) (by decide), g5]),
    (by rw [r74 6, r73 6 (by decide) (by decide), r72 6 (by decide) (by decide), g6]),
    (by rw [r74 11, r73 11 (by decide) (by decide), r72 11 (by decide) (by decide), g11])⟩

end Lantern.Proofs.ARM64.ProcessBuilderPendingPayments
