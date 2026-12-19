import LanternProofs.ParticipationMatching
import LanternProofs.GetUnslashedParticipatingIndices
import LanternProofs.ARM64.GetUnslashedParticipatingIndices.Branches

namespace Lantern.Proofs.ARM64.GetUnslashedParticipatingIndices

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.GetUnslashedParticipatingIndices
open Lantern.Proofs.GetUnslashedParticipatingIndices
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


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {j : Nat}

def bumpLog (e : Env) (_a : Args) : List Event := [
    ev e 53]


theorem runBump (ha : admitted e m a) (_he : Entry m a)
    (h : Ready e 53 s)
    (g0 : get s 0 = addr (source a idx))
    (g1 : get s 1 = addr (atFlag a idx))
    (g2 : get s 2 = addr (a.epoch))
    (g3 : get s 3 = addr (a.bit))
    (g4 : get s 4 = addr (a.out))
    (g5 : get s 5 = addr (a.validators))
    (g6 : get s 6 = addr (idx))
    (g7 : get s 7 = addr (j)) :
    ∃ t, Ready e 54 t ∧
      Segment e s t (bumpLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (source a idx) ∧
      get t 1 = addr (atFlag a idx) ∧
      get t 2 = addr (a.epoch) ∧
      get t 3 = addr (a.bit) ∧
      get t 4 = addr (a.out) ∧
      get t 5 = addr (a.validators) ∧
      get t 6 = addr (idx) ∧
      get t 7 = addr (j+1) := by
  let s53 := s
  have h53 : Ready e 53 s53 := h
  have b53 : s53.mem.read8 = s.mem.read8 := rfl
  have cpu53 : e.prog.evalInst (immOp .ADD 7 7 0x1) s53 = (put s53 7 (addr (j+1))).advancePC := by
    rw [Lantern.ARM64.ForkDataRoot.addImm,g7];exact congrArg (fun w => (put s53 7 w).advancePC) ((BitVec.ofNat_add (j) 1).symm)
  obtain ⟨s54,h54,p53,x53,r53,m53⟩ := register ha h53 (by decide)
    (op:=immOp .ADD 7 7 0x1) rfl rfl rfl 7 (by decide) _ cpu53 [] (Event.mk.injEq .. |>.mpr ⟨h53.pc,h53.sp,rfl,rfl⟩)
  have b54 : s54.mem.read8 = s.mem.read8 := by rw [m53]
  exact ⟨_,
    h54,
    p53,
    b54,
    (by rw [r53 0 (by decide) (by decide), g0]),
    (by rw [r53 1 (by decide) (by decide), g1]),
    (by rw [r53 2 (by decide) (by decide), g2]),
    (by rw [r53 3 (by decide) (by decide), g3]),
    (by rw [r53 4 (by decide) (by decide), g4]),
    (by rw [r53 5 (by decide) (by decide), g5]),
    (by rw [r53 6 (by decide) (by decide), g6]),
    x53⟩

end Lantern.Proofs.ARM64.GetUnslashedParticipatingIndices
