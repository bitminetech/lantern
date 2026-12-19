import LanternProofs.SlashingPenaltyAgreement
import LanternProofs.ARM64.ProcessSlashings.CpuLemmas

namespace Lantern.Proofs.ARM64.ProcessSlashings

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.ProcessSlashings
open Lantern.Proofs.ProcessSlashings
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
variable {acc : Nat} {xs : Array UInt64}
def doneLog (e : Env) (a : Args) : List Event := [
    ev e 94 (wr (a.out) 8),
    ev e 95]


theorem runDone (ha : admitted e m a) (he : Entry m a)
    (h : Ready e 94 s)
    (g3 : get s 3 = addr (a.out)) :
    ∃ t, Ready e 96 t ∧
      Segment e s t (doneLog e a) ∧
      Wrote s.mem.read8 t.mem.read8 (a.out) 8 (0) ∧
      get t 0 = addr (0) := by
  let s94 := s
  have h94 : Ready e 94 s94 := h
  have b94 : s94.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s95,h95,p94,wr94,r94⟩ := publish ha h94 (by decide)
    (outSpan he).fit (outSpan he).wr 31 3 0 rfl
    (by rw [g3];exact BitVec.add_zero _) (v:=0) (by decide) (by rw [ite_eq_left rfl];exact (by rfl))
  rw [b94] at wr94
  have b95 := wr94
  have cpu95 : e.prog.evalInst (movZ 0 0x0) s95 = (put s95 0 (addr (0))).advancePC := by
    rw [movZStep];rfl
  obtain ⟨s96,h96,p95,x95,r95,m95⟩ := register ha h95 (by decide)
    (op:=movZ 0 0x0) rfl rfl rfl 0 (by decide) _ cpu95 [] (Event.mk.injEq .. |>.mpr ⟨h95.pc,h95.sp,rfl,rfl⟩)
  have b96 : Wrote s.mem.read8 s96.mem.read8 (a.out) 8 (0) := by rw [m95];exact b95
  exact ⟨_,
    h96,
    (p94.join p95),
    b96,
    x95⟩

end Lantern.Proofs.ARM64.ProcessSlashings
