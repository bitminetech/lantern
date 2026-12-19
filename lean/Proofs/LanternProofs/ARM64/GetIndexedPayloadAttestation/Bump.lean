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
def bumpLog (e : Env) (_a : Args) (_j : Nat) : List Event := [
    ev e 37,
    ev e 38,
    ev e 39]


theorem runBump (ha : admitted e m a) (_he : Entry m a)
    (hj : j < groups a.preset)
    (h : Ready e 37 s)
    (g0 : get s 0 = addr (seat a (pos a (j+1) 0)))
    (g1 : get s 1 = addr (maskAddr a j))
    (g2 : get s 2 = addr (cell a (selected a (pos a (j+1) 0)).length))
    (g3 : get s 3 = addr (a.out))
    (g6 : get s 6 = addr (groups a.preset - j)) :
    ∃ t, Ready e (if j+1 < groups a.preset then 26 else 40) t ∧
      Segment e s t (bumpLog e a j) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (seat a (pos a (j+1) 0)) ∧
      get t 1 = addr (maskAddr a (j+1)) ∧
      get t 2 = addr (cell a (selected a (pos a (j+1) 0)).length) ∧
      get t 3 = addr (a.out) ∧
      get t 6 = addr (groups a.preset-(j+1)) := by
  let s37 := s
  have h37 : Ready e 37 s37 := h
  have b37 : s37.mem.read8 = s.mem.read8 := rfl
  have cpu37 : e.prog.evalInst (immOp .ADD 1 1 0x8) s37 = (put s37 1 (addr (maskAddr a (j+1)))).advancePC := by
    rw [Lantern.ARM64.ForkDataRoot.addImm,g1];exact congrArg (fun w => (put s37 1 w).advancePC) (plusAddr _ 8 _ (by unfold maskAddr;omega))
  obtain ⟨s38,h38,p37,x37,r37,m37⟩ := register ha h37 (by decide)
    (op:=immOp .ADD 1 1 0x8) rfl rfl rfl 1 (by decide) _ cpu37 [] (Event.mk.injEq .. |>.mpr ⟨h37.pc,h37.sp,rfl,rfl⟩)
  have b38 : s38.mem.read8 = s.mem.read8 := by rw [m37]
  have cpu38 : e.prog.evalInst (immOp .SUB 6 6 0x1) s38 = (put s38 6 (addr (groups a.preset-(j+1)))).advancePC := by
    have step : e.prog.evalInst (immOp .SUB 6 6 1) s38 = (put s38 6 (get s38 6 - 1)).advancePC := by
      change (put s38 6 (AddWithCarry64 (get s38 6) (~~~1) true).1).advancePC = _
      rw [subResult]
    rw [step,r37 6 (by decide) (by decide),g6,decLeft hj]
  obtain ⟨s39,h39,p38,x38,r38,m38⟩ := register ha h38 (by decide)
    (op:=immOp .SUB 6 6 0x1) rfl rfl rfl 6 (by decide) _ cpu38 [] (Event.mk.injEq .. |>.mpr ⟨h38.pc,h38.sp,rfl,rfl⟩)
  have b39 : s39.mem.read8 = s.mem.read8 := by rw [m38];exact b38
  obtain ⟨s40,h40,p39,m39,r39⟩ := cbnz ha h39 (by decide) (j:=26) 6 (-52)
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (j+1 < groups a.preset)
    (by rw [x38];exact nonzero hj (by cases a.preset <;> decide))
  have b40 : s40.mem.read8 = s.mem.read8 := by rw [m39];exact b39
  exact ⟨_,
    h40,
    ((p37.join p38).join p39),
    b40,
    (by rw [r39 0, r38 0 (by decide) (by decide), r37 0 (by decide) (by decide), g0]),
    (by rw [r39 1, r38 1 (by decide) (by decide), x37]),
    (by rw [r39 2, r38 2 (by decide) (by decide), r37 2 (by decide) (by decide), g2]),
    (by rw [r39 3, r38 3 (by decide) (by decide), r37 3 (by decide) (by decide), g3]),
    (by rw [r39 6, x38])⟩

end Lantern.Proofs.ARM64.GetIndexedPayloadAttestation
