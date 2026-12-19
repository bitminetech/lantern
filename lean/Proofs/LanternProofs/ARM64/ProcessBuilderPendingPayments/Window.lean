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
def windowLog (e : Env) (_a : Args) : List Event := [
    ev e 53,
    ev e 54,
    ev e 55,
    ev e 56]


theorem runWindow (ha : admitted e m a) (_he : Entry m a)
    (h : Ready e 53 s)
    (g0 : get s 0 = addr (a.state))
    (g3 : get s 3 = addr (a.out))
    (g5 : get s 5 = addr (entryAt a a.count))
    (g6 : get s 6 = addr (a.count))
    (g11 : get s 11 = addr (header a))
    (g4 : get s 4 = addr (quorum a)) :
    ∃ t, Ready e 57 t ∧
      Segment e s t (windowLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 1 = addr (pay a (7*0)) ∧
      get t 2 = addr (slots a-0) ∧
      get t 3 = addr (a.out) ∧
      get t 4 = addr (quorum a) ∧
      get t 5 = addr (entryAt a (a.count+0)) ∧
      get t 6 = addr (a.count+0) ∧
      get t 11 = addr (header a) := by
  let s53 := s
  have h53 : Ready e 53 s53 := h
  have b53 : s53.mem.read8 = s.mem.read8 := rfl
  have cpu53 : e.prog.evalInst (movZ 1 (if a.preset = .mainnet then 51472 else 10648)) s53 = (put s53 1 (addr ((payOffset a.preset) % 65536))).advancePC := by
    rw [movZStep];generalize a.preset = pr;cases pr <;> rfl
  obtain ⟨s54,h54,p53,x53,r53,m53⟩ := register ha h53 (by decide)
    (op:=movZ 1 (if a.preset = .mainnet then 51472 else 10648)) rfl rfl rfl 1 (by decide) _ cpu53 [] (Event.mk.injEq .. |>.mpr ⟨h53.pc,h53.sp,rfl,rfl⟩)
  have b54 : s54.mem.read8 = s.mem.read8 := by rw [m53]
  have cpu54 : e.prog.evalInst (.moveWide .W64 .MOVK (r 1) (if a.preset = .mainnet then 41 else 0) 16) s54 = (put s54 1 (addr (payOffset a.preset))).advancePC := by
    change (put s54 1 ((get s54 1 &&& ~~~((0xffff#64) <<< 16)) |||
      (((if a.preset = .mainnet then 41 else 0) : BitVec 16).zeroExtend 64 <<< 16))).advancePC = _
    rw [x53];generalize a.preset = pr;cases pr <;> rfl
  obtain ⟨s55,h55,p54,x54,r54,m54⟩ := register ha h54 (by decide)
    (op:=.moveWide .W64 .MOVK (r 1) (if a.preset = .mainnet then 41 else 0) 16) rfl rfl rfl 1 (by decide) _ cpu54 [] (Event.mk.injEq .. |>.mpr ⟨h54.pc,h54.sp,rfl,rfl⟩)
  have b55 : s55.mem.read8 = s.mem.read8 := by rw [m54];exact b54
  have cpu55 : e.prog.evalInst (.addSubShift .W64 .ADD (r 1) (r 0) (r 1) .LSL 0) s55 = (put s55 1 (addr (pay a (7*0)))).advancePC := by
    change e.prog.evalInst (regOp .ADD (r 1) (r 0) (r 1)) s55 = _
    rw [addRegStep,r54 0 (by decide) (by decide),r53 0 (by decide) (by decide),g0,x54]
    exact congrArg (fun w => (put s55 1 w).advancePC) (plusAddr (a.state) (payOffset a.preset) (pay a (7*0)) (by unfold pay;omega))
  obtain ⟨s56,h56,p55,x55,r55,m55⟩ := register ha h55 (by decide)
    (op:=.addSubShift .W64 .ADD (r 1) (r 0) (r 1) .LSL 0) rfl rfl rfl 1 (by decide) _ cpu55 [] (Event.mk.injEq .. |>.mpr ⟨h55.pc,h55.sp,rfl,rfl⟩)
  have b56 : s56.mem.read8 = s.mem.read8 := by rw [m55];exact b55
  have cpu56 : e.prog.evalInst (movZ 2 (if a.preset = .mainnet then 32 else 8)) s56 = (put s56 2 (addr (slots a))).advancePC := by
    rw [movZStep];unfold slots;generalize a.preset = pr;cases pr <;> rfl
  obtain ⟨s57,h57,p56,x56,r56,m56⟩ := register ha h56 (by decide)
    (op:=movZ 2 (if a.preset = .mainnet then 32 else 8)) rfl rfl rfl 2 (by decide) _ cpu56 [] (Event.mk.injEq .. |>.mpr ⟨h56.pc,h56.sp,rfl,rfl⟩)
  have b57 : s57.mem.read8 = s.mem.read8 := by rw [m56];exact b56
  exact ⟨_,
    h57,
    (((p53.join p54).join p55).join p56),
    b57,
    (by rw [r56 0 (by decide) (by decide), r55 0 (by decide) (by decide), r54 0 (by decide) (by decide), r53 0 (by decide) (by decide), g0]),
    (by rw [r56 1 (by decide) (by decide), x55]),
    (by rw [x56];rfl),
    (by rw [r56 3 (by decide) (by decide), r55 3 (by decide) (by decide), r54 3 (by decide) (by decide), r53 3 (by decide) (by decide), g3]),
    (by rw [r56 4 (by decide) (by decide), r55 4 (by decide) (by decide), r54 4 (by decide) (by decide), r53 4 (by decide) (by decide), g4]),
    (by rw [r56 5 (by decide) (by decide),r55 5 (by decide) (by decide),r54 5 (by decide) (by decide),r53 5 (by decide) (by decide),g5];rfl),
    (by rw [r56 6 (by decide) (by decide),r55 6 (by decide) (by decide),r54 6 (by decide) (by decide),r53 6 (by decide) (by decide),g6];rfl),
    (by rw [r56 11 (by decide) (by decide), r55 11 (by decide) (by decide), r54 11 (by decide) (by decide), r53 11 (by decide) (by decide), g11])⟩

end Lantern.Proofs.ARM64.ProcessBuilderPendingPayments
