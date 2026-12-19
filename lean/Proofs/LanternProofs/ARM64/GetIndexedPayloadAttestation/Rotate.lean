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
def rotateLog (e : Env) (_a : Args) (_idx : Nat) : List Event := [
    ev e 54,
    ev e 55,
    ev e 56,
    ev e 57]


theorem runRotate (ha : admitted e m a) (_he : Entry m a)
    (hi : idx < 6)
    (h : Ready e 54 s)
    (g0 : get s 0 = addr (a.out+168))
    (g1 : get s 1 = addr (payloadAddr a (3 * idx)))
    (g2 : get s 2 = addr (dest a (3 * idx)))
    (g3 : get s 3 = addr (a.out))
    (g6 : get s 6 = addr (6 - idx)) :
    ∃ t, Ready e (if idx+1 < 6 then 48 else 58) t ∧
      Segment e s t (rotateLog e a idx) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.out+168) ∧
      get t 1 = addr (payloadAddr a (3*(idx+1))) ∧
      get t 2 = addr (dest a (3*(idx+1))) ∧
      get t 3 = addr (a.out) ∧
      get t 6 = addr (6-(idx+1)) := by
  let s54 := s
  have h54 : Ready e 54 s54 := h
  have b54 : s54.mem.read8 = s.mem.read8 := rfl
  have cpu54 : e.prog.evalInst (immOp .ADD 1 1 0x18) s54 = (put s54 1 (addr (payloadAddr a (3*(idx+1))))).advancePC := by
    rw [Lantern.ARM64.ForkDataRoot.addImm,g1];exact congrArg (fun w => (put s54 1 w).advancePC) (plusAddr _ 24 _ (by unfold payloadAddr;omega))
  obtain ⟨s55,h55,p54,x54,r54,m54⟩ := register ha h54 (by decide)
    (op:=immOp .ADD 1 1 0x18) rfl rfl rfl 1 (by decide) _ cpu54 [] (Event.mk.injEq .. |>.mpr ⟨h54.pc,h54.sp,rfl,rfl⟩)
  have b55 : s55.mem.read8 = s.mem.read8 := by rw [m54]
  have cpu55 : e.prog.evalInst (immOp .ADD 2 2 0x18) s55 = (put s55 2 (addr (dest a (3*(idx+1))))).advancePC := by
    rw [Lantern.ARM64.ForkDataRoot.addImm,r54 2 (by decide) (by decide),g2];exact congrArg (fun w => (put s55 2 w).advancePC) (plusAddr _ 24 _ (by unfold dest;omega))
  obtain ⟨s56,h56,p55,x55,r55,m55⟩ := register ha h55 (by decide)
    (op:=immOp .ADD 2 2 0x18) rfl rfl rfl 2 (by decide) _ cpu55 [] (Event.mk.injEq .. |>.mpr ⟨h55.pc,h55.sp,rfl,rfl⟩)
  have b56 : s56.mem.read8 = s.mem.read8 := by rw [m55];exact b55
  have cpu56 : e.prog.evalInst (immOp .SUB 6 6 0x1) s56 = (put s56 6 (addr (6-(idx+1)))).advancePC := by
    have step : e.prog.evalInst (immOp .SUB 6 6 1) s56 = (put s56 6 (get s56 6 - 1)).advancePC := by
      change (put s56 6 (AddWithCarry64 (get s56 6) (~~~1) true).1).advancePC = _
      rw [subResult]
    rw [step,r55 6 (by decide) (by decide),r54 6 (by decide) (by decide),g6,decLeft hi]
  obtain ⟨s57,h57,p56,x56,r56,m56⟩ := register ha h56 (by decide)
    (op:=immOp .SUB 6 6 0x1) rfl rfl rfl 6 (by decide) _ cpu56 [] (Event.mk.injEq .. |>.mpr ⟨h56.pc,h56.sp,rfl,rfl⟩)
  have b57 : s57.mem.read8 = s.mem.read8 := by rw [m56];exact b56
  obtain ⟨s58,h58,p57,m57,r57⟩ := cbnz ha h57 (by decide) (j:=48) 6 (-36)
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (idx+1 < 6)
    (by rw [x56];exact nonzero hi (by decide))
  have b58 : s58.mem.read8 = s.mem.read8 := by rw [m57];exact b57
  exact ⟨_,
    h58,
    (((p54.join p55).join p56).join p57),
    b58,
    (by rw [r57 0, r56 0 (by decide) (by decide), r55 0 (by decide) (by decide), r54 0 (by decide) (by decide), g0]),
    (by rw [r57 1, r56 1 (by decide) (by decide), r55 1 (by decide) (by decide), x54]),
    (by rw [r57 2, r56 2 (by decide) (by decide), x55]),
    (by rw [r57 3, r56 3 (by decide) (by decide), r55 3 (by decide) (by decide), r54 3 (by decide) (by decide), g3]),
    (by rw [r57 6, x56])⟩

end Lantern.Proofs.ARM64.GetIndexedPayloadAttestation
