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
def floorLog (e : Env) (_a : Args) : List Event := [
    ev e 42,
    ev e 43,
    ev e 44,
    ev e 45]


theorem runFloor (ha : admitted e m a) (_he : Entry m a)
    (small : acc < 2^64)
    (h : Ready e 42 s)
    (g0 : get s 0 = addr (a.state))
    (g3 : get s 3 = addr (a.out))
    (g5 : get s 5 = addr (entryAt a a.count))
    (g6 : get s 6 = addr (a.count))
    (g11 : get s 11 = addr (header a))
    (g7 : get s 7 = addr (acc)) :
    ∃ t, Ready e (if 1000000000 ≤ acc then 47 else 46) t ∧
      Segment e s t (floorLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 3 = addr (a.out) ∧
      get t 5 = addr (entryAt a a.count) ∧
      get t 6 = addr (a.count) ∧
      get t 11 = addr (header a) ∧
      get t 7 = addr (acc) ∧
      get t 8 = addr (1000000000) := by
  let s42 := s
  have h42 : Ready e 42 s42 := h
  have b42 : s42.mem.read8 = s.mem.read8 := rfl
  have cpu42 : e.prog.evalInst (movZ 8 0xca00) s42 = (put s42 8 (addr ((1000000000) % 65536))).advancePC := by
    rw [movZStep];generalize a.preset = pr;cases pr <;> rfl
  obtain ⟨s43,h43,p42,x42,r42,m42⟩ := register ha h42 (by decide)
    (op:=movZ 8 0xca00) rfl rfl rfl 8 (by decide) _ cpu42 [] (Event.mk.injEq .. |>.mpr ⟨h42.pc,h42.sp,rfl,rfl⟩)
  have b43 : s43.mem.read8 = s.mem.read8 := by rw [m42]
  have cpu43 : e.prog.evalInst (.moveWide .W64 .MOVK (r 8) 15258 16) s43 = (put s43 8 (addr (1000000000))).advancePC := by
    change (put s43 8 ((get s43 8 &&& ~~~((0xffff#64) <<< 16)) |||
      ((15258 : BitVec 16).zeroExtend 64 <<< 16))).advancePC = _
    rw [x42];generalize a.preset = pr;cases pr <;> rfl
  obtain ⟨s44,h44,p43,x43,r43,m43⟩ := register ha h43 (by decide)
    (op:=.moveWide .W64 .MOVK (r 8) 15258 16) rfl rfl rfl 8 (by decide) _ cpu43 [] (Event.mk.injEq .. |>.mpr ⟨h43.pc,h43.sp,rfl,rfl⟩)
  have b44 : s44.mem.read8 = s.mem.read8 := by rw [m43];exact b43
  obtain ⟨s45,h45,p44,flags44,m44,r44⟩ := compareStep ha h44 (by decide) 7 8 rfl
  have b45 : s45.mem.read8 = s.mem.read8 := by rw [m44];exact b44
  obtain ⟨s46,h46,p45,m45,r45⟩ := branch ha h45 (by decide) (j:=47) .CS 8
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (1000000000 ≤ acc)
    (by rw [flags44];simp only [ConditionHolds,subC,Bool.not_eq_true,decide_eq_true_eq,decide_eq_false_iff_not,Nat.not_le];rw [r43 7 (by decide) (by decide),r42 7 (by decide) (by decide),g7,x43,addrVal small,addrVal (show 1000000000 < 2^64 by decide)])
  have b46 : s46.mem.read8 = s.mem.read8 := by rw [m45];exact b45
  exact ⟨_,
    h46,
    (((p42.join p43).join p44).join p45),
    b46,
    (by rw [r45 0, r44 0, r43 0 (by decide) (by decide), r42 0 (by decide) (by decide), g0]),
    (by rw [r45 3, r44 3, r43 3 (by decide) (by decide), r42 3 (by decide) (by decide), g3]),
    (by rw [r45 5, r44 5, r43 5 (by decide) (by decide), r42 5 (by decide) (by decide), g5]),
    (by rw [r45 6, r44 6, r43 6 (by decide) (by decide), r42 6 (by decide) (by decide), g6]),
    (by rw [r45 11, r44 11, r43 11 (by decide) (by decide), r42 11 (by decide) (by decide), g11]),
    (by rw [r45 7, r44 7, r43 7 (by decide) (by decide), r42 7 (by decide) (by decide), g7]),
    (by rw [r45 8, r44 8, x43])⟩

end Lantern.Proofs.ARM64.ProcessBuilderPendingPayments
