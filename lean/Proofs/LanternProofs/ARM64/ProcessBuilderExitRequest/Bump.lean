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

def bumpLog (e : Env) (_a : Args) (_idx : Nat) (_pos : Nat) (_acc : Nat) : List Event := [
    ev e 57,
    ev e 58,
    ev e 59]


theorem runBump (ha : admitted e m a) (_he : Entry m a)
    (hp : permitted a (.bump false idx pos acc))
    (_orig : s.mem.read8 = m)
    (h : Ready e 57 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (a.state+a.start+40*pos))
    (g2 : get s 2 = addr (a.config))
    (g3 : get s 3 = addr (a.count-pos))
    (g4 : get s 4 = addr (a.out))
    (g5 : get s 5 = addr (record a idx))
    (g6 : get s 6 = addr (idx))
    (g7 : get s 7 = addr (acc)) :
    ∃ t, Ready e 50 t ∧
      Segment e s t (bumpLog e a idx pos acc) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 1 = addr (a.state+a.start+40*(pos+1)) ∧
      get t 2 = addr (a.config) ∧
      get t 3 = addr (a.count-(pos+1)) ∧
      get t 4 = addr (a.out) ∧
      get t 5 = addr (record a idx) ∧
      get t 6 = addr (idx) ∧
      get t 7 = addr (acc) := by
  let s57 := s
  have h57 : Ready e 57 s57 := h
  have b57 : s57.mem.read8 = s.mem.read8 := rfl
  obtain ⟨hi,hj,small⟩ := hp
  unfold cap at small
  change pos < a.count at hj
  have cpu57 : e.prog.evalInst (immOp .ADD 1 1 0x28) s57 = (put s57 1 (addr (a.state+a.start+40*pos+40))).advancePC := by
    rw [Lantern.ARM64.ForkDataRoot.addImm,g1];exact congrArg (fun w => (put s57 1 w).advancePC) ((plusAddr _ 40 _ rfl))
  obtain ⟨s58,h58,p57,x57,r57,m57⟩ := register ha h57 (by decide)
    (op:=immOp .ADD 1 1 0x28) rfl rfl rfl 1 (by decide) _ cpu57 [] (Event.mk.injEq .. |>.mpr ⟨h57.pc,h57.sp,rfl,rfl⟩)
  have b58 : s58.mem.read8 = s.mem.read8 := by rw [m57]
  have cpu58 : e.prog.evalInst (immOp .SUB 3 3 0x1) s58 = (put s58 3 (addr (a.count-(pos+1)))).advancePC := by
    have step : e.prog.evalInst (immOp .SUB 3 3 1) s58 = (put s58 3 (get s58 3 - 1)).advancePC := by
      change (put s58 3 (AddWithCarry64 (get s58 3) (~~~1) true).1).advancePC = _
      rw [subResult]
    rw [step,r57 3 (by decide) (by decide),g3,decLeft hj]
  obtain ⟨s59,h59,p58,x58,r58,m58⟩ := register ha h58 (by decide)
    (op:=immOp .SUB 3 3 0x1) rfl rfl rfl 3 (by decide) _ cpu58 [] (Event.mk.injEq .. |>.mpr ⟨h58.pc,h58.sp,rfl,rfl⟩)
  have b59 : s59.mem.read8 = s.mem.read8 := by rw [m58];exact b58
  obtain ⟨s60,h60,p59,m59,r59⟩ := back59 ha h59
  have b60 : s60.mem.read8 = s.mem.read8 := by rw [m59];exact b59
  exact ⟨_,
    h60,
    ((p57.join p58).join p59),
    b60,
    (by rw [r59 0, r58 0 (by decide) (by decide), r57 0 (by decide) (by decide), g0]),
    (by rw [r59 1,r58 1 (by decide) (by decide),x57];apply congrArg addr;omega),
    (by rw [r59 2, r58 2 (by decide) (by decide), r57 2 (by decide) (by decide), g2]),
    (by rw [r59 3, x58]),
    (by rw [r59 4, r58 4 (by decide) (by decide), r57 4 (by decide) (by decide), g4]),
    (by rw [r59 5, r58 5 (by decide) (by decide), r57 5 (by decide) (by decide), g5]),
    (by rw [r59 6, r58 6 (by decide) (by decide), r57 6 (by decide) (by decide), g6]),
    (by rw [r59 7, r58 7 (by decide) (by decide), r57 7 (by decide) (by decide), g7])⟩

end Lantern.Proofs.ARM64.ProcessBuilderExitRequest
