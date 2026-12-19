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
def testLog (e : Env) (_a : Args) (_j : Nat) (_k : Nat) : List Event := [
    ev e 28,
    ev e 29]


theorem runTest (ha : admitted e m a) (he : Entry m a)
    (hj : j < groups a.preset)
    (hk : k < bits a.preset)
    (h : Ready e 28 s)
    (g0 : get s 0 = addr (seat a (pos a j k)))
    (g1 : get s 1 = addr (maskAddr a j))
    (g2 : get s 2 = addr (cell a (selected a (pos a j k)).length))
    (g3 : get s 3 = addr (a.out))
    (g6 : get s 6 = addr (groups a.preset - j))
    (g4 : get s 4 = addr (mask a j k))
    (g5 : get s 5 = addr (bits a.preset - k)) :
    ∃ t, Ready e (if chosen a (pos a j k) ≠ true then 33 else 30) t ∧
      Segment e s t (testLog e a j k) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (seat a (pos a j k)) ∧
      get t 1 = addr (maskAddr a j) ∧
      get t 2 = addr (cell a (selected a (pos a j k)).length) ∧
      get t 3 = addr (a.out) ∧
      get t 6 = addr (groups a.preset - j) ∧
      get t 4 = addr (mask a j k) ∧
      get t 5 = addr (bits a.preset - k) := by
  let s28 := s
  have h28 : Ready e 28 s28 := h
  have b28 : s28.mem.read8 = s.mem.read8 := rfl
  have cpu28 : e.prog.evalInst (.logicalImm .W64 .AND (r 7) (r 4) 1) s28 = (put s28 7 (addr (mask a j k % 2))).advancePC := by
    have mv : e.prog.evalInst (.logicalImm .W64 .AND (r 7) (r 4) 1) s28 = (put s28 7 (get s28 4 &&& 1#64)).advancePC := by
      generalize a.preset = pr
      cases pr <;> rfl
    rw [mv,g4];exact congrArg (fun w => (put s28 7 w).advancePC) (bitEq he hj k)
  obtain ⟨s29,h29,p28,x28,r28,m28⟩ := register ha h28 (by decide)
    (op:=.logicalImm .W64 .AND (r 7) (r 4) 1) rfl rfl rfl 7 (by decide) _ cpu28 [] (Event.mk.injEq .. |>.mpr ⟨h28.pc,h28.sp,rfl,rfl⟩)
  have b29 : s29.mem.read8 = s.mem.read8 := by rw [m28]
  obtain ⟨s30,h30,p29,m29,r29⟩ := cbz ha h29 (by decide) (j:=33) 7 (16)
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (chosen a (pos a j k) ≠ true)
    (by rw [x28];exact zeroBit hk)
  have b30 : s30.mem.read8 = s.mem.read8 := by rw [m29];exact b29
  exact ⟨_,
    h30,
    (p28.join p29),
    b30,
    (by rw [r29 0, r28 0 (by decide) (by decide), g0]),
    (by rw [r29 1, r28 1 (by decide) (by decide), g1]),
    (by rw [r29 2, r28 2 (by decide) (by decide), g2]),
    (by rw [r29 3, r28 3 (by decide) (by decide), g3]),
    (by rw [r29 6, r28 6 (by decide) (by decide), g6]),
    (by rw [r29 4, r28 4 (by decide) (by decide), g4]),
    (by rw [r29 5, r28 5 (by decide) (by decide), g5])⟩

end Lantern.Proofs.ARM64.GetIndexedPayloadAttestation
