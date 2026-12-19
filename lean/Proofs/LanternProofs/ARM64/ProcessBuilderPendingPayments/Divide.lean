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
def divideLog (e : Env) (_a : Args) : List Event := [
    ev e 52]


theorem runDivide (ha : admitted e m a) (_he : Entry m a)
    (small : acc < 2^64)
    (h : Ready e 52 s)
    (g0 : get s 0 = addr (a.state))
    (g3 : get s 3 = addr (a.out))
    (g5 : get s 5 = addr (entryAt a a.count))
    (g6 : get s 6 = addr (a.count))
    (g11 : get s 11 = addr (header a))
    (g8 : get s 8 = addr (scaled a acc))
    (g4 : get s 4 = addr (10)) :
    ∃ t, Ready e 53 t ∧
      Segment e s t (divideLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 3 = addr (a.out) ∧
      get t 5 = addr (entryAt a a.count) ∧
      get t 6 = addr (a.count) ∧
      get t 11 = addr (header a) ∧
      get t 4 = addr (scaled a acc / 10) := by
  let s52 := s
  have h52 : Ready e 52 s52 := h
  have b52 : s52.mem.read8 = s.mem.read8 := rfl
  have cpu52 : e.prog.evalInst (.dataProc2 .W64 .UDIV (r 4) (r 8) (r 4)) s52 = (put s52 4 (addr (scaled a acc / 10))).advancePC := by
    have nz : (get s52 4 == 0#64) = false := by rw [g4];rfl
    have val : get s52 8 / get s52 4 = addr (scaled a acc / 10) := by
      rw [g8,g4]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_udiv,addrVal (scaledLt a small),addrVal (show 10 < 2^64 by decide),
        addrVal (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (scaledLt a small))]
    simp only [Program.evalInst,execInstWithSvc,execDataProc2,State.readReg]
    change (put s52 4 (if get s52 4 == 0#64 then 0 else get s52 8 / get s52 4)).advancePC = _
    rw [nz,ite_eq_right (by decide),val]
  obtain ⟨s53,h53,p52,x52,r52,m52⟩ := register ha h52 (by decide)
    (op:=.dataProc2 .W64 .UDIV (r 4) (r 8) (r 4)) rfl rfl rfl 4 (by decide) _ cpu52 [] (Event.mk.injEq .. |>.mpr ⟨h52.pc,h52.sp,rfl,rfl⟩)
  have b53 : s53.mem.read8 = s.mem.read8 := by rw [m52]
  exact ⟨_,
    h53,
    p52,
    b53,
    (by rw [r52 0 (by decide) (by decide), g0]),
    (by rw [r52 3 (by decide) (by decide), g3]),
    (by rw [r52 5 (by decide) (by decide), g5]),
    (by rw [r52 6 (by decide) (by decide), g6]),
    (by rw [r52 11 (by decide) (by decide), g11]),
    x52⟩

end Lantern.Proofs.ARM64.ProcessBuilderPendingPayments
