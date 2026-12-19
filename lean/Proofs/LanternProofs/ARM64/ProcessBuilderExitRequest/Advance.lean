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

def advanceLog (e : Env) (_a : Args) (_idx : Nat) : List Event := [
    ev e 19,
    ev e 20,
    ev e 21,
    ev e 22]


theorem runAdvance (ha : admitted e m a) (_he : Entry m a)
    (hp : permitted a (.advance idx))
    (_orig : s.mem.read8 = m)
    (h : Ready e 19 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (a.request))
    (g2 : get s 2 = addr (a.config))
    (g3 : get s 3 = addr (a.size - idx))
    (g4 : get s 4 = addr (a.out))
    (g5 : get s 5 = addr (record a idx))
    (g6 : get s 6 = addr (idx)) :
    ∃ t, Ready e 7 t ∧
      Segment e s t (advanceLog e a idx) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 1 = addr (a.request) ∧
      get t 2 = addr (a.config) ∧
      get t 3 = addr (a.size-(idx+1)) ∧
      get t 4 = addr (a.out) ∧
      get t 5 = addr (record a (idx+1)) ∧
      get t 6 = addr ((idx+1)) := by
  let s19 := s
  have h19 : Ready e 19 s19 := h
  have b19 : s19.mem.read8 = s.mem.read8 := rfl
  have hi : idx < a.size := hp
  have cpu19 : e.prog.evalInst (immOp .ADD 5 5 0x60) s19 = (put s19 5 (addr (record a idx+96))).advancePC := by
    rw [Lantern.ARM64.ForkDataRoot.addImm,g5];exact congrArg (fun w => (put s19 5 w).advancePC) ((plusAddr _ 96 _ rfl))
  obtain ⟨s20,h20,p19,x19,r19,m19⟩ := register ha h19 (by decide)
    (op:=immOp .ADD 5 5 0x60) rfl rfl rfl 5 (by decide) _ cpu19 [] (Event.mk.injEq .. |>.mpr ⟨h19.pc,h19.sp,rfl,rfl⟩)
  have b20 : s20.mem.read8 = s.mem.read8 := by rw [m19]
  have cpu20 : e.prog.evalInst (immOp .ADD 6 6 0x1) s20 = (put s20 6 (addr (idx+1))).advancePC := by
    rw [Lantern.ARM64.ForkDataRoot.addImm,r19 6 (by decide) (by decide),g6];exact congrArg (fun w => (put s20 6 w).advancePC) ((plusAddr _ 1 _ rfl))
  obtain ⟨s21,h21,p20,x20,r20,m20⟩ := register ha h20 (by decide)
    (op:=immOp .ADD 6 6 0x1) rfl rfl rfl 6 (by decide) _ cpu20 [] (Event.mk.injEq .. |>.mpr ⟨h20.pc,h20.sp,rfl,rfl⟩)
  have b21 : s21.mem.read8 = s.mem.read8 := by rw [m20];exact b20
  have cpu21 : e.prog.evalInst (immOp .SUB 3 3 0x1) s21 = (put s21 3 (addr (a.size-(idx+1)))).advancePC := by
    have step : e.prog.evalInst (immOp .SUB 3 3 1) s21 = (put s21 3 (get s21 3 - 1)).advancePC := by
      change (put s21 3 (AddWithCarry64 (get s21 3) (~~~1) true).1).advancePC = _
      rw [subResult]
    rw [step,r20 3 (by decide) (by decide),r19 3 (by decide) (by decide),g3,decLeft hi]
  obtain ⟨s22,h22,p21,x21,r21,m21⟩ := register ha h21 (by decide)
    (op:=immOp .SUB 3 3 0x1) rfl rfl rfl 3 (by decide) _ cpu21 [] (Event.mk.injEq .. |>.mpr ⟨h21.pc,h21.sp,rfl,rfl⟩)
  have b22 : s22.mem.read8 = s.mem.read8 := by rw [m21];exact b21
  obtain ⟨s23,h23,p22,m22,r22⟩ := back22 ha h22
  have b23 : s23.mem.read8 = s.mem.read8 := by rw [m22];exact b22
  exact ⟨_,
    h23,
    (((p19.join p20).join p21).join p22),
    b23,
    (by rw [r22 0, r21 0 (by decide) (by decide), r20 0 (by decide) (by decide), r19 0 (by decide) (by decide), g0]),
    (by rw [r22 1, r21 1 (by decide) (by decide), r20 1 (by decide) (by decide), r19 1 (by decide) (by decide), g1]),
    (by rw [r22 2, r21 2 (by decide) (by decide), r20 2 (by decide) (by decide), r19 2 (by decide) (by decide), g2]),
    (by rw [r22 3, x21]),
    (by rw [r22 4, r21 4 (by decide) (by decide), r20 4 (by decide) (by decide), r19 4 (by decide) (by decide), g4]),
    (by rw [r22 5,r21 5 (by decide) (by decide),r20 5 (by decide) (by decide),x19];apply congrArg addr;unfold record;omega),
    (by rw [r22 6, r21 6 (by decide) (by decide), x20])⟩

end Lantern.Proofs.ARM64.ProcessBuilderExitRequest
