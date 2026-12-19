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

def paybumpLog (e : Env) (_a : Args) (_idx : Nat) (_pos : Nat) (_acc : Nat) : List Event := [
    ev e 70,
    ev e 71,
    ev e 72]


theorem runPayBump (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.bump true idx pos acc))
    (_orig : s.mem.read8 = m)
    (h : Ready e 70 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (payBase a+56*pos))
    (g2 : get s 2 = addr (a.config))
    (g3 : get s 3 = addr (length a-pos))
    (g4 : get s 4 = addr (a.out))
    (g5 : get s 5 = addr (record a idx))
    (g6 : get s 6 = addr (idx))
    (g7 : get s 7 = addr (acc)) :
    ∃ t, Ready e (if pos+1 ≠ length a then 64 else 73) t ∧
      Segment e s t (paybumpLog e a idx pos acc) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 1 = addr (payBase a+56*(pos+1)) ∧
      get t 2 = addr (a.config) ∧
      get t 3 = addr (length a-(pos+1)) ∧
      get t 4 = addr (a.out) ∧
      get t 5 = addr (record a idx) ∧
      get t 6 = addr (idx) ∧
      get t 7 = addr (acc) := by
  let s70 := s
  have h70 : Ready e 70 s70 := h
  have b70 : s70.mem.read8 = s.mem.read8 := rfl
  obtain ⟨hi,hj,small⟩ := hp
  unfold cap at small
  change pos < length a at hj
  have cpu70 : e.prog.evalInst (immOp .ADD 1 1 0x38) s70 = (put s70 1 (addr (payBase a+56*pos+56))).advancePC := by
    rw [Lantern.ARM64.ForkDataRoot.addImm,g1];exact congrArg (fun w => (put s70 1 w).advancePC) ((plusAddr _ 56 _ rfl))
  obtain ⟨s71,h71,p70,x70,r70,m70⟩ := register ha h70 (by decide)
    (op:=immOp .ADD 1 1 0x38) rfl rfl rfl 1 (by decide) _ cpu70 [] (Event.mk.injEq .. |>.mpr ⟨h70.pc,h70.sp,rfl,rfl⟩)
  have b71 : s71.mem.read8 = s.mem.read8 := by rw [m70]
  have cpu71 : e.prog.evalInst (immOp .SUB 3 3 0x1) s71 = (put s71 3 (addr (length a-(pos+1)))).advancePC := by
    have step : e.prog.evalInst (immOp .SUB 3 3 1) s71 = (put s71 3 (get s71 3 - 1)).advancePC := by
      change (put s71 3 (AddWithCarry64 (get s71 3) (~~~1) true).1).advancePC = _
      rw [subResult]
    rw [step,r70 3 (by decide) (by decide),g3,decLeft hj]
  obtain ⟨s72,h72,p71,x71,r71,m71⟩ := register ha h71 (by decide)
    (op:=immOp .SUB 3 3 0x1) rfl rfl rfl 3 (by decide) _ cpu71 [] (Event.mk.injEq .. |>.mpr ⟨h71.pc,h71.sp,rfl,rfl⟩)
  have b72 : s72.mem.read8 = s.mem.read8 := by rw [m71];exact b71
  obtain ⟨s73,h73,p72,m72,r72⟩ := cbnz ha h72 (by decide) (j:=64) 3 (-32)
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (pos+1 ≠ length a)
    (by rw [x71];exact not_congr ((addrZero (d:=length a-(pos+1)) (by have := bounds he;omega)).trans (by omega)))
  have b73 : s73.mem.read8 = s.mem.read8 := by rw [m72];exact b72
  exact ⟨_,
    h73,
    ((p70.join p71).join p72),
    b73,
    (by rw [r72 0, r71 0 (by decide) (by decide), r70 0 (by decide) (by decide), g0]),
    (by rw [r72 1,r71 1 (by decide) (by decide),x70];apply congrArg addr;omega),
    (by rw [r72 2, r71 2 (by decide) (by decide), r70 2 (by decide) (by decide), g2]),
    (by rw [r72 3, x71]),
    (by rw [r72 4, r71 4 (by decide) (by decide), r70 4 (by decide) (by decide), g4]),
    (by rw [r72 5, r71 5 (by decide) (by decide), r70 5 (by decide) (by decide), g5]),
    (by rw [r72 6, r71 6 (by decide) (by decide), r70 6 (by decide) (by decide), g6]),
    (by rw [r72 7, r71 7 (by decide) (by decide), r70 7 (by decide) (by decide), g7])⟩

end Lantern.Proofs.ARM64.ProcessBuilderExitRequest
