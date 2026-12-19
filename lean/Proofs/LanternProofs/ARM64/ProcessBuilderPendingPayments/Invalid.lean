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
def invalidLog (e : Env) (a : Args) : List Event := [
    ev e 90,
    ev e 91 (wr (a.out) 8),
    ev e 92]


theorem runInvalid (ha : admitted e m a) (he : Entry m a)
    (h : Ready e 90 s)
    (g3 : get s 3 = addr (a.out)) :
    ∃ t, Ready e 93 t ∧
      Segment e s t (invalidLog e a) ∧
      Wrote s.mem.read8 t.mem.read8 (a.out) 8 (4) ∧
      get t 0 = addr (0) := by
  let s90 := s
  have h90 : Ready e 90 s90 := h
  have b90 : s90.mem.read8 = s.mem.read8 := rfl
  have cpu90 : e.prog.evalInst (movZ 8 0x4) s90 = (put s90 8 (addr (4))).advancePC := by
    rw [movZStep];rfl
  obtain ⟨s91,h91,p90,x90,r90,m90⟩ := register ha h90 (by decide)
    (op:=movZ 8 0x4) rfl rfl rfl 8 (by decide) _ cpu90 [] (Event.mk.injEq .. |>.mpr ⟨h90.pc,h90.sp,rfl,rfl⟩)
  have b91 : s91.mem.read8 = s.mem.read8 := by rw [m90]
  obtain ⟨s92,h92,p91,wr91,r91⟩ := publish ha h91 (by decide)
    (outSpan he).fit (outSpan he).wr 8 3 0 rfl
    (by rw [r90 3 (by decide) (by decide),g3];exact BitVec.add_zero _) (v:=4) (by decide) (by rw [ite_eq_right (by decide)];exact x90)
  rw [b91] at wr91
  have b92 := wr91
  have cpu92 : e.prog.evalInst (movZ 0 0x0) s92 = (put s92 0 (addr (0))).advancePC := by
    rw [movZStep];rfl
  obtain ⟨s93,h93,p92,x92,r92,m92⟩ := register ha h92 (by decide)
    (op:=movZ 0 0x0) rfl rfl rfl 0 (by decide) _ cpu92 [] (Event.mk.injEq .. |>.mpr ⟨h92.pc,h92.sp,rfl,rfl⟩)
  have b93 : Wrote s.mem.read8 s93.mem.read8 (a.out) 8 (4) := by rw [m92];exact b92
  exact ⟨_,
    h93,
    ((p90.join p91).join p92),
    b93,
    x92⟩

end Lantern.Proofs.ARM64.ProcessBuilderPendingPayments
