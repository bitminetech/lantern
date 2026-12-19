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
def invalidLog (e : Env) (a : Args) : List Event := [
    ev e 97,
    ev e 98 (wr (a.out) 8),
    ev e 99]


theorem runInvalid (ha : admitted e m a) (he : Entry m a)
    (h : Ready e 97 s)
    (g3 : get s 3 = addr (a.out)) :
    ∃ t, Ready e 100 t ∧
      Segment e s t (invalidLog e a) ∧
      Wrote s.mem.read8 t.mem.read8 (a.out) 8 (4) ∧
      get t 0 = addr (0) := by
  let s97 := s
  have h97 : Ready e 97 s97 := h
  have b97 : s97.mem.read8 = s.mem.read8 := rfl
  have cpu97 : e.prog.evalInst (movZ 8 0x4) s97 = (put s97 8 (addr (4))).advancePC := by
    rw [movZStep];rfl
  obtain ⟨s98,h98,p97,x97,r97,m97⟩ := register ha h97 (by decide)
    (op:=movZ 8 0x4) rfl rfl rfl 8 (by decide) _ cpu97 [] (Event.mk.injEq .. |>.mpr ⟨h97.pc,h97.sp,rfl,rfl⟩)
  have b98 : s98.mem.read8 = s.mem.read8 := by rw [m97]
  obtain ⟨s99,h99,p98,wr98,r98⟩ := publish ha h98 (by decide)
    (outSpan he).fit (outSpan he).wr 8 3 0 rfl
    (by rw [r97 3 (by decide) (by decide),g3];exact BitVec.add_zero _) (v:=4) (by decide) (by rw [ite_eq_right (by decide)];exact x97)
  rw [b98] at wr98
  have b99 := wr98
  have cpu99 : e.prog.evalInst (movZ 0 0x0) s99 = (put s99 0 (addr (0))).advancePC := by
    rw [movZStep];rfl
  obtain ⟨s100,h100,p99,x99,r99,m99⟩ := register ha h99 (by decide)
    (op:=movZ 0 0x0) rfl rfl rfl 0 (by decide) _ cpu99 [] (Event.mk.injEq .. |>.mpr ⟨h99.pc,h99.sp,rfl,rfl⟩)
  have b100 : Wrote s.mem.read8 s100.mem.read8 (a.out) 8 (4) := by rw [m99];exact b99
  exact ⟨_,
    h100,
    ((p97.join p98).join p99),
    b100,
    x99⟩

end Lantern.Proofs.ARM64.ProcessSlashings
