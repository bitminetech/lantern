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
def lengthLog (e : Env) (a : Args) : List Event := [
    ev e 42,
    ev e 43,
    ev e 44,
    ev e 45 (wr (a.out+16) 8),
    ev e 46,
    ev e 47]


theorem runLength (ha : admitted e m a) (he : Entry m a)
    (en : sufficient a)
    (hit : available a)
    (h : Ready e 42 s)
    (g1 : get s 1 = addr (body a))
    (g2 : get s 2 = addr (cell a (signers a).length))
    (g3 : get s 3 = addr (a.out)) :
    ∃ t, Ready e 48 t ∧
      Segment e s t (lengthLog e a) ∧
      Wrote s.mem.read8 t.mem.read8 (a.out+16) 8 ((signers a).length) ∧
      get t 0 = addr (a.out+168) ∧
      get t 1 = addr (payloadAddr a (3*0)) ∧
      get t 2 = addr (dest a (3*0)) ∧
      get t 3 = addr (a.out) ∧
      get t 6 = addr (6-0) := by
  let s42 := s
  have h42 : Ready e 42 s42 := h
  have b42 : s42.mem.read8 = s.mem.read8 := rfl
  have cpu42 : e.prog.evalInst (immOp .ADD 0 3 0xa8) s42 = (put s42 0 (addr (a.out+168))).advancePC := by
    rw [Lantern.ARM64.ForkDataRoot.addImm,g3];exact congrArg (fun w => (put s42 0 w).advancePC) (plusAddr _ 168 _ rfl)
  obtain ⟨s43,h43,p42,x42,r42,m42⟩ := register ha h42 (by decide)
    (op:=immOp .ADD 0 3 0xa8) rfl rfl rfl 0 (by decide) _ cpu42 [] (Event.mk.injEq .. |>.mpr ⟨h42.pc,h42.sp,rfl,rfl⟩)
  have b43 : s43.mem.read8 = s.mem.read8 := by rw [m42]
  have cpu43 : e.prog.evalInst (.addSubShift .W64 .SUB (r 2) (r 2) (r 0) .LSL 0) s43 = (put s43 2 (addr (8*(signers a).length))).advancePC := by
    change e.prog.evalInst (regOp .SUB (r 2) (r 2) (r 0)) s43 = _
    rw [subRegStep,r42 2 (by decide) (by decide),g2,x42,lengthDiff]
  obtain ⟨s44,h44,p43,x43,r43,m43⟩ := register ha h43 (by decide)
    (op:=.addSubShift .W64 .SUB (r 2) (r 2) (r 0) .LSL 0) rfl rfl rfl 2 (by decide) _ cpu43 [] (Event.mk.injEq .. |>.mpr ⟨h43.pc,h43.sp,rfl,rfl⟩)
  have b44 : s44.mem.read8 = s.mem.read8 := by rw [m43];exact b43
  have cpu44 : e.prog.evalInst (.bitfield .W64 .UBFM (r 2) (r 2) 3 63) s44 = (put s44 2 (addr ((signers a).length))).advancePC := by
    have mv : e.prog.evalInst (.bitfield .W64 .UBFM (r 2) (r 2) 3 63) s44 = (put s44 2 (get s44 2 >>> (3:Nat))).advancePC := by
      generalize a.preset = pr
      cases pr <;> rfl
    rw [mv,x43];exact congrArg (fun w => (put s44 2 w).advancePC) (shiftCount a)
  obtain ⟨s45,h45,p44,x44,r44,m44⟩ := register ha h44 (by decide)
    (op:=.bitfield .W64 .UBFM (r 2) (r 2) 3 63) rfl rfl rfl 2 (by decide) _ cpu44 [] (Event.mk.injEq .. |>.mpr ⟨h44.pc,h44.sp,rfl,rfl⟩)
  have b45 : s45.mem.read8 = s.mem.read8 := by rw [m44];exact b44
  obtain ⟨s46,h46,p45,wr45,r45⟩ := publish ha h45 (by decide)
    (fixedSpan he en hit (off:=16) (by decide)).fit (fixedSpan he en hit (off:=16) (by decide)).wr 2 3 16 rfl
    (by rw [r44 3 (by decide) (by decide),r43 3 (by decide) (by decide),r42 3 (by decide) (by decide),g3];apply plusAddr (y:=16);omega) (v:=(signers a).length) (by have := lengthBound a;have := sizes a;omega) (by rw [ite_eq_right (by decide)];exact x44)
  rw [b45] at wr45
  have b46 := wr45
  have cpu46 : e.prog.evalInst (immOp .ADD 2 3 0x18) s46 = (put s46 2 (addr (dest a (3*0)))).advancePC := by
    rw [Lantern.ARM64.ForkDataRoot.addImm,r45 3,r44 3 (by decide) (by decide),r43 3 (by decide) (by decide),r42 3 (by decide) (by decide),g3];exact congrArg (fun w => (put s46 2 w).advancePC) (plusAddr _ 24 _ rfl)
  obtain ⟨s47,h47,p46,x46,r46,m46⟩ := register ha h46 (by decide)
    (op:=immOp .ADD 2 3 0x18) rfl rfl rfl 2 (by decide) _ cpu46 [] (Event.mk.injEq .. |>.mpr ⟨h46.pc,h46.sp,rfl,rfl⟩)
  have b47 : Wrote s.mem.read8 s47.mem.read8 (a.out+16) 8 ((signers a).length) := by rw [m46];exact b46
  have cpu47 : e.prog.evalInst (movZ 6 0x6) s47 = (put s47 6 (addr (6))).advancePC := by
    rw [movZStep];rfl
  obtain ⟨s48,h48,p47,x47,r47,m47⟩ := register ha h47 (by decide)
    (op:=movZ 6 0x6) rfl rfl rfl 6 (by decide) _ cpu47 [] (Event.mk.injEq .. |>.mpr ⟨h47.pc,h47.sp,rfl,rfl⟩)
  have b48 : Wrote s.mem.read8 s48.mem.read8 (a.out+16) 8 ((signers a).length) := by rw [m47];exact b47
  exact ⟨_,
    h48,
    (((((p42.join p43).join p44).join p45).join p46).join p47),
    b48,
    (by rw [r47 0 (by decide) (by decide), r46 0 (by decide) (by decide), r45 0, r44 0 (by decide) (by decide), r43 0 (by decide) (by decide), x42]),
    (by rw [r47 1 (by decide) (by decide),r46 1 (by decide) (by decide),r45 1,r44 1 (by decide) (by decide),r43 1 (by decide) (by decide),r42 1 (by decide) (by decide),g1];rfl),
    (by rw [r47 2 (by decide) (by decide), x46]),
    (by rw [r47 3 (by decide) (by decide), r46 3 (by decide) (by decide), r45 3, r44 3 (by decide) (by decide), r43 3 (by decide) (by decide), r42 3 (by decide) (by decide), g3]),
    (by rw [x47])⟩

end Lantern.Proofs.ARM64.GetIndexedPayloadAttestation
