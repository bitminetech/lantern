import LanternProofs.PayloadIndexArithmetic
import LanternProofs.ARM64.GetIndexedPayloadAttestation.CpuLemmas

namespace Lantern.Proofs.ARM64.GetIndexedPayloadAttestation

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.GetIndexedPayloadAttestation
open Lantern.Proofs.GetIndexedPayloadAttestation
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
open Lantern.Reference.GetPtc (count width slotsPerEpoch)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {j : Nat}
def tailLog (e : Env) (_a : Args) : List Event := [
    ev e 58]


theorem runTail (ha : admitted e m a)
    (h : Ready e 58 s)
    (g0 : get s 0 = addr (a.out+168))
    (g3 : get s 3 = addr (a.out)) :
    ∃ t, Ready e 59 t ∧
      Segment e s t (tailLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.out+168) ∧
      get t 1 = addr (a.out+16) := by
  let s58 := s
  have h58 : Ready e 58 s58 := h
  have b58 : s58.mem.read8 = s.mem.read8 := rfl
  have cpu58 : e.prog.evalInst (immOp .ADD 1 3 0x10) s58 = (put s58 1 (addr (a.out+16))).advancePC := by
    rw [Lantern.ARM64.ForkDataRoot.addImm,g3];exact congrArg (fun w => (put s58 1 w).advancePC) (plusAddr _ 16 _ rfl)
  obtain ⟨s59,h59,p58,x58,r58,m58⟩ := register ha h58 (by decide)
    (op:=immOp .ADD 1 3 0x10) rfl rfl rfl 1 (by decide) _ cpu58 [] (Event.mk.injEq .. |>.mpr ⟨h58.pc,h58.sp,rfl,rfl⟩)
  have b59 : s59.mem.read8 = s.mem.read8 := by rw [m58]
  exact ⟨_,
    h59,
    p58,
    b59,
    (by rw [r58 0 (by decide) (by decide), g0]),
    x58⟩

end Lantern.Proofs.ARM64.GetIndexedPayloadAttestation
