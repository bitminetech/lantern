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
def windowLog (e : Env) (_a : Args) : List Event := [
    ev e 11,
    ev e 12,
    ev e 13,
    ev e 14]


theorem runWindow (ha : admitted e m a) (he : Entry m a)
    (h : Ready e 11 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (a.vote))
    (g3 : get s 3 = addr (a.out))
    (g4 : get s 4 = addr (a.requested))
    (g5 : get s 5 = addr (nowEpoch a))
    (g7 : get s 7 = addr (epoch a)) :
    ∃ t, Ready e (if ¬rangeOk a then 62 else 15) t ∧
      Segment e s t (windowLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 1 = addr (a.vote) ∧
      get t 3 = addr (a.out) ∧
      get t 4 = addr (a.requested) ∧
      get t 7 = addr (delta a) := by
  let s11 := s
  have h11 : Ready e 11 s11 := h
  have b11 : s11.mem.read8 = s.mem.read8 := rfl
  have cpu11 : e.prog.evalInst (immOp .ADD 7 7 0x1) s11 = (put s11 7 (addr (epoch a+1))).advancePC := by
    rw [Lantern.ARM64.ForkDataRoot.addImm,g7];exact congrArg (fun w => (put s11 7 w).advancePC) (plusAddr _ 1 _ rfl)
  obtain ⟨s12,h12,p11,x11,r11,m11⟩ := register ha h11 (by decide)
    (op:=immOp .ADD 7 7 0x1) rfl rfl rfl 7 (by decide) _ cpu11 [] (Event.mk.injEq .. |>.mpr ⟨h11.pc,h11.sp,rfl,rfl⟩)
  have b12 : s12.mem.read8 = s.mem.read8 := by rw [m11]
  have cpu12 : e.prog.evalInst (.addSubShift .W64 .SUB (r 7) (r 7) (r 5) .LSL 0) s12 = (put s12 7 (addr (delta a))).advancePC := by
    change e.prog.evalInst (regOp .SUB (r 7) (r 7) (r 5)) s12 = _
    rw [subRegStep,x11,r11 5 (by decide) (by decide),g5,← show addr (epoch a) + 1 = addr (epoch a+1) from plusAddr _ 1 _ rfl,deltaAddr]
  obtain ⟨s13,h13,p12,x12,r12,m12⟩ := register ha h12 (by decide)
    (op:=.addSubShift .W64 .SUB (r 7) (r 7) (r 5) .LSL 0) rfl rfl rfl 7 (by decide) _ cpu12 [] (Event.mk.injEq .. |>.mpr ⟨h12.pc,h12.sp,rfl,rfl⟩)
  have b13 : s13.mem.read8 = s.mem.read8 := by rw [m12];exact b12
  obtain ⟨s14,h14,p13,flags13,m13,r13⟩ := compareImm ha h13 (by decide) 7 3 rfl
  have b14 : s14.mem.read8 = s.mem.read8 := by rw [m13];exact b13
  obtain ⟨s15,h15,p14,m14,r14⟩ := branch ha h14 (by decide) (j:=62) .CS 192
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (¬rangeOk a)
    (by rw [flags13];simp only [ConditionHolds,subC,decide_eq_true_eq];rw [x12,addrVal (deltaLt a)];change 3 ≤ delta a ↔ _;rw [← Nat.not_lt,deltaOk he])
  have b15 : s15.mem.read8 = s.mem.read8 := by rw [m14];exact b14
  exact ⟨_,
    h15,
    (((p11.join p12).join p13).join p14),
    b15,
    (by rw [r14 0, r13 0, r12 0 (by decide) (by decide), r11 0 (by decide) (by decide), g0]),
    (by rw [r14 1, r13 1, r12 1 (by decide) (by decide), r11 1 (by decide) (by decide), g1]),
    (by rw [r14 3, r13 3, r12 3 (by decide) (by decide), r11 3 (by decide) (by decide), g3]),
    (by rw [r14 4, r13 4, r12 4 (by decide) (by decide), r11 4 (by decide) (by decide), g4]),
    (by rw [r14 7, r13 7, x12])⟩

end Lantern.Proofs.ARM64.GetIndexedPayloadAttestation
