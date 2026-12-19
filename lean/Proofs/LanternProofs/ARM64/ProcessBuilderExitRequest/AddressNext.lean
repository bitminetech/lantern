import LanternProofs.ProcessBuilderExitRequest.Access
import LanternProofs.ARM64.ProcessBuilderExitRequest.Extra

namespace Lantern.Proofs.ARM64.ProcessBuilderExitRequest

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.ProcessBuilderExitRequest
open Lantern.Proofs.ProcessBuilderExitRequest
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
variable {pos acc : Nat}

def addressnextLog (e : Env) (_a : Args) (_idx : Nat) (_k : Nat) : List Event := [
    ev e 40,
    ev e 41,
    ev e 42]


theorem runAddressNext (ha : admitted e m a) (_he : Entry m a)
    (hp : permitted a (.addressNext idx k))
    (_orig : s.mem.read8 = m)
    (h : Ready e 40 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (a.request))
    (g2 : get s 2 = addr (a.config))
    (g4 : get s 4 = addr (a.out))
    (g5 : get s 5 = addr (record a idx))
    (g6 : get s 6 = addr (idx))
    (g7 : get s 7 = addr (k)) :
    ∃ t, Ready e (if k+1 ≠ 20 then 34 else 43) t ∧
      Segment e s t (addressnextLog e a idx k) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 1 = addr (a.request) ∧
      get t 2 = addr (a.config) ∧
      get t 4 = addr (a.out) ∧
      get t 5 = addr (record a idx) ∧
      get t 6 = addr (idx) ∧
      get t 7 = addr ((k+1)) := by
  let s40 := s
  have h40 : Ready e 40 s40 := h
  have b40 : s40.mem.read8 = s.mem.read8 := rfl
  obtain ⟨hi,hk⟩ := hp
  have cpu40 : e.prog.evalInst (immOp .ADD 7 7 0x1) s40 = (put s40 7 (addr (k+1))).advancePC := by
    rw [Lantern.ARM64.ForkDataRoot.addImm,g7];exact congrArg (fun w => (put s40 7 w).advancePC) ((plusAddr _ 1 _ rfl))
  obtain ⟨s41,h41,p40,x40,r40,m40⟩ := register ha h40 (by decide)
    (op:=immOp .ADD 7 7 0x1) rfl rfl rfl 7 (by decide) _ cpu40 [] (Event.mk.injEq .. |>.mpr ⟨h40.pc,h40.sp,rfl,rfl⟩)
  have b41 : s41.mem.read8 = s.mem.read8 := by rw [m40]
  obtain ⟨s42,h42,p41,flags41,m41,r41⟩ := compare20 ha h41 (by decide) rfl
  have b42 : s42.mem.read8 = s.mem.read8 := by rw [m41];exact b41
  obtain ⟨s43,h43,p42,m42,r42⟩ := branch ha h42 (by decide) (j:=34) .NE (-32)
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (k+1 ≠ 20)
    (by rw [flags41,x40];simp only [ConditionHolds,subZ,Bool.not_eq_true',beq_eq_false_iff_ne];exact subNe (by omega) (by decide))
  have b43 : s43.mem.read8 = s.mem.read8 := by rw [m42];exact b42
  exact ⟨_,
    h43,
    ((p40.join p41).join p42),
    b43,
    (by rw [r42 0, r41 0, r40 0 (by decide) (by decide), g0]),
    (by rw [r42 1, r41 1, r40 1 (by decide) (by decide), g1]),
    (by rw [r42 2, r41 2, r40 2 (by decide) (by decide), g2]),
    (by rw [r42 4, r41 4, r40 4 (by decide) (by decide), g4]),
    (by rw [r42 5, r41 5, r40 5 (by decide) (by decide), g5]),
    (by rw [r42 6, r41 6, r40 6 (by decide) (by decide), g6]),
    (by rw [r42 7, r41 7, x40])⟩

end Lantern.Proofs.ARM64.ProcessBuilderExitRequest
