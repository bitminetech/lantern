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
def prepareLog (e : Env) (_a : Args) : List Event := [
    ev e 76,
    ev e 77,
    ev e 78,
    ev e 79]


theorem runPrepare (ha : admitted e m a) (_he : Entry m a)
    (h : Ready e 76 s)
    (g0 : get s 0 = addr (a.state))
    (g3 : get s 3 = addr (a.out))
    (g1 : get s 1 = addr (pay a (7*slots a))) :
    ∃ t, Ready e 80 t ∧
      Segment e s t (prepareLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (pay a 0) ∧
      get t 1 = addr (pay a (7*slots a+0)) ∧
      get t 2 = addr (7*slots a-0) ∧
      get t 3 = addr (a.out) := by
  let s76 := s
  have h76 : Ready e 76 s76 := h
  have b76 : s76.mem.read8 = s.mem.read8 := rfl
  have cpu76 : e.prog.evalInst (movZ 8 (if a.preset = .mainnet then 51472 else 10648)) s76 = (put s76 8 (addr ((payOffset a.preset) % 65536))).advancePC := by
    rw [movZStep];generalize a.preset = pr;cases pr <;> rfl
  obtain ⟨s77,h77,p76,x76,r76,m76⟩ := register ha h76 (by decide)
    (op:=movZ 8 (if a.preset = .mainnet then 51472 else 10648)) rfl rfl rfl 8 (by decide) _ cpu76 [] (Event.mk.injEq .. |>.mpr ⟨h76.pc,h76.sp,rfl,rfl⟩)
  have b77 : s77.mem.read8 = s.mem.read8 := by rw [m76]
  have cpu77 : e.prog.evalInst (.moveWide .W64 .MOVK (r 8) (if a.preset = .mainnet then 41 else 0) 16) s77 = (put s77 8 (addr (payOffset a.preset))).advancePC := by
    change (put s77 8 ((get s77 8 &&& ~~~((0xffff#64) <<< 16)) |||
      (((if a.preset = .mainnet then 41 else 0) : BitVec 16).zeroExtend 64 <<< 16))).advancePC = _
    rw [x76];generalize a.preset = pr;cases pr <;> rfl
  obtain ⟨s78,h78,p77,x77,r77,m77⟩ := register ha h77 (by decide)
    (op:=.moveWide .W64 .MOVK (r 8) (if a.preset = .mainnet then 41 else 0) 16) rfl rfl rfl 8 (by decide) _ cpu77 [] (Event.mk.injEq .. |>.mpr ⟨h77.pc,h77.sp,rfl,rfl⟩)
  have b78 : s78.mem.read8 = s.mem.read8 := by rw [m77];exact b77
  have cpu78 : e.prog.evalInst (.addSubShift .W64 .ADD (r 0) (r 0) (r 8) .LSL 0) s78 = (put s78 0 (addr (pay a 0))).advancePC := by
    change e.prog.evalInst (regOp .ADD (r 0) (r 0) (r 8)) s78 = _
    rw [addRegStep,r77 0 (by decide) (by decide),r76 0 (by decide) (by decide),g0,x77]
    exact congrArg (fun w => (put s78 0 w).advancePC) (plusAddr (a.state) (payOffset a.preset) (pay a 0) (by unfold pay;omega))
  obtain ⟨s79,h79,p78,x78,r78,m78⟩ := register ha h78 (by decide)
    (op:=.addSubShift .W64 .ADD (r 0) (r 0) (r 8) .LSL 0) rfl rfl rfl 0 (by decide) _ cpu78 [] (Event.mk.injEq .. |>.mpr ⟨h78.pc,h78.sp,rfl,rfl⟩)
  have b79 : s79.mem.read8 = s.mem.read8 := by rw [m78];exact b78
  have cpu79 : e.prog.evalInst (movZ 2 (if a.preset = .mainnet then 224 else 56)) s79 = (put s79 2 (addr (7*slots a))).advancePC := by
    rw [movZStep];unfold slots;generalize a.preset = pr;cases pr <;> rfl
  obtain ⟨s80,h80,p79,x79,r79,m79⟩ := register ha h79 (by decide)
    (op:=movZ 2 (if a.preset = .mainnet then 224 else 56)) rfl rfl rfl 2 (by decide) _ cpu79 [] (Event.mk.injEq .. |>.mpr ⟨h79.pc,h79.sp,rfl,rfl⟩)
  have b80 : s80.mem.read8 = s.mem.read8 := by rw [m79];exact b79
  exact ⟨_,
    h80,
    (((p76.join p77).join p78).join p79),
    b80,
    (by rw [r79 0 (by decide) (by decide), x78]),
    (by rw [r79 1 (by decide) (by decide),r78 1 (by decide) (by decide),r77 1 (by decide) (by decide),r76 1 (by decide) (by decide),g1];rfl),
    (by rw [x79];rfl),
    (by rw [r79 3 (by decide) (by decide), r78 3 (by decide) (by decide), r77 3 (by decide) (by decide), r76 3 (by decide) (by decide), g3])⟩

end Lantern.Proofs.ARM64.ProcessBuilderPendingPayments
