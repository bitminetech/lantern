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

def invalidLog (e : Env) (a : Args) : List Event := [
    ev e 83,
    ev e 84 (wr (a.out) 8),
    ev e 85]


theorem runInvalid (ha : admitted e m a) (he : Entry m a)
    (_hp : permitted a (.invalid))
    (_orig : s.mem.read8 = m)
    (h : Ready e 83 s)
    (g4 : get s 4 = addr (a.out)) :
    ∃ t, Ready e 86 t ∧
      Segment e s t (invalidLog e a) ∧
      Wrote s.mem.read8 t.mem.read8 (a.out) 8 (4) ∧
      get t 0 = addr (0) := by
  let s83 := s
  have h83 : Ready e 83 s83 := h
  have b83 : s83.mem.read8 = s.mem.read8 := rfl
  have cpu83 : e.prog.evalInst (movZ 0 0x4) s83 = (put s83 0 (addr (4))).advancePC := by
    rw [movZStep];rfl
  obtain ⟨s84,h84,p83,x83,r83,m83⟩ := register ha h83 (by decide)
    (op:=movZ 0 0x4) rfl rfl rfl 0 (by decide) _ cpu83 [] (Event.mk.injEq .. |>.mpr ⟨h83.pc,h83.sp,rfl,rfl⟩)
  have b84 : s84.mem.read8 = s.mem.read8 := by rw [m83]
  obtain ⟨s85,h85,p84,wr84,r84⟩ := publish ha h84 (by decide)
    (outSpan he).fit (outSpan he).wr 0 4 0 rfl
    (by rw [r83 4 (by decide) (by decide),g4];exact plusAddr _ 0 _ rfl) (v:=4) (by decide) (by rw [ite_eq_right (by decide)];exact x83)
  rw [b84] at wr84
  have b85 := wr84
  have cpu85 : e.prog.evalInst (movZ 0 0x0) s85 = (put s85 0 (addr (0))).advancePC := by
    rw [movZStep];rfl
  obtain ⟨s86,h86,p85,x85,r85,m85⟩ := register ha h85 (by decide)
    (op:=movZ 0 0x0) rfl rfl rfl 0 (by decide) _ cpu85 [] (Event.mk.injEq .. |>.mpr ⟨h85.pc,h85.sp,rfl,rfl⟩)
  have b86 : Wrote s.mem.read8 s86.mem.read8 (a.out) 8 (4) := by rw [m85];exact b85
  exact ⟨_,
    h86,
    ((p83.join p84).join p85),
    b86,
    x85⟩

end Lantern.Proofs.ARM64.ProcessBuilderExitRequest
