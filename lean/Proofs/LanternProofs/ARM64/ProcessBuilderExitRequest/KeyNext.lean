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

def keynextLog (e : Env) (_a : Args) (_idx : Nat) (_k : Nat) : List Event := [
    ev e 15,
    ev e 16,
    ev e 17]


theorem runKeyNext (ha : admitted e m a) (_he : Entry m a)
    (hp : permitted a (.keyNext idx k))
    (_orig : s.mem.read8 = m)
    (h : Ready e 15 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (a.request))
    (g2 : get s 2 = addr (a.config))
    (g3 : get s 3 = addr (a.size - idx))
    (g4 : get s 4 = addr (a.out))
    (g5 : get s 5 = addr (record a idx))
    (g6 : get s 6 = addr (idx))
    (g7 : get s 7 = addr (k)) :
    ∃ t, Ready e (if k+4 ≠ 48 then 9 else 18) t ∧
      Segment e s t (keynextLog e a idx k) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 1 = addr (a.request) ∧
      get t 2 = addr (a.config) ∧
      get t 3 = addr (a.size - idx) ∧
      get t 4 = addr (a.out) ∧
      get t 5 = addr (record a idx) ∧
      get t 6 = addr (idx) ∧
      get t 7 = addr ((k+4)) := by
  let s15 := s
  have h15 : Ready e 15 s15 := h
  have b15 : s15.mem.read8 = s.mem.read8 := rfl
  obtain ⟨hi,hk,le⟩ := hp
  have cpu15 : e.prog.evalInst (immOp .ADD 7 7 0x4) s15 = (put s15 7 (addr (k+4))).advancePC := by
    rw [Lantern.ARM64.ForkDataRoot.addImm,g7];exact congrArg (fun w => (put s15 7 w).advancePC) ((plusAddr _ 4 _ rfl))
  obtain ⟨s16,h16,p15,x15,r15,m15⟩ := register ha h15 (by decide)
    (op:=immOp .ADD 7 7 0x4) rfl rfl rfl 7 (by decide) _ cpu15 [] (Event.mk.injEq .. |>.mpr ⟨h15.pc,h15.sp,rfl,rfl⟩)
  have b16 : s16.mem.read8 = s.mem.read8 := by rw [m15]
  obtain ⟨s17,h17,p16,flags16,m16,r16⟩ := compare48 ha h16 (by decide) rfl
  have b17 : s17.mem.read8 = s.mem.read8 := by rw [m16];exact b16
  obtain ⟨s18,h18,p17,m17,r17⟩ := branch ha h17 (by decide) (j:=9) .NE (-32)
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (k+4 ≠ 48)
    (by rw [flags16,x15];simp only [ConditionHolds,subZ,Bool.not_eq_true',beq_eq_false_iff_ne];exact subNe (by omega) (by decide))
  have b18 : s18.mem.read8 = s.mem.read8 := by rw [m17];exact b17
  exact ⟨_,
    h18,
    ((p15.join p16).join p17),
    b18,
    (by rw [r17 0, r16 0, r15 0 (by decide) (by decide), g0]),
    (by rw [r17 1, r16 1, r15 1 (by decide) (by decide), g1]),
    (by rw [r17 2, r16 2, r15 2 (by decide) (by decide), g2]),
    (by rw [r17 3, r16 3, r15 3 (by decide) (by decide), g3]),
    (by rw [r17 4, r16 4, r15 4 (by decide) (by decide), g4]),
    (by rw [r17 5, r16 5, r15 5 (by decide) (by decide), g5]),
    (by rw [r17 6, r16 6, r15 6 (by decide) (by decide), g6]),
    (by rw [r17 7, r16 7, x15])⟩

end Lantern.Proofs.ARM64.ProcessBuilderExitRequest
