import LanternProofs.InactivityArithmetic
import LanternProofs.InactivityFold
import LanternProofs.ARM64.ProcessInactivityUpdates.Branches

namespace Lantern.Proofs.ARM64.ProcessInactivityUpdates

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.ProcessInactivityUpdates
open Lantern.Proofs.ProcessInactivityUpdates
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
open EthLib.Consensus (hasFlag)
def flagLog (e : Env) (a : Args) (idx : Nat) : List Event := [
    ev e 44 (rd (atFlag a idx) 1),
    ev e 45,
    ev e 46]


theorem runFlag (ha : admitted e m a) (he : Entry m a)
    (read : Progress m a s.mem.read8 idx)
    (hi : idx < a.validators)
    (h : Ready e 44 s)
    (g0 : get s 0 = addr (source a idx))
    (g1 : get s 1 = addr (biasPtr a))
    (g2 : get s 2 = addr (recovery a))
    (g3 : get s 3 = addr (a.out))
    (g4 : get s 4 = addr (current a))
    (g5 : get s 5 = addr (atFlag a idx))
    (g6 : get s 6 = addr (dest a idx))
    (g7 : get s 7 = addr (a.validators - idx)) :
    ∃ t, Ready e (if hasFlag (a.flags idx) 1 = false then 56 else 47) t ∧
      Segment e s t (flagLog e a idx) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (source a idx) ∧
      get t 1 = addr (biasPtr a) ∧
      get t 2 = addr (recovery a) ∧
      get t 3 = addr (a.out) ∧
      get t 4 = addr (current a) ∧
      get t 5 = addr (atFlag a idx) ∧
      get t 6 = addr (dest a idx) ∧
      get t 7 = addr (a.validators - idx) := by
  let s44 := s
  have h44 : Ready e 44 s44 := h
  have b44 : s44.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s45,h45,p44,x44,r44,m44⟩ := readOne ha h44 (by decide) 8 5 0 (by decide) rfl
    (flagSpan he hi).fit (flagSpan he hi).rd
    (by rw [g5];exact BitVec.add_zero _) ((a.flags idx).toNat) (by rw [b44];exact (read.read (Nat.le_of_lt hi) (flagSpan he hi)).trans (flagEq he hi))
  have b45 : s45.mem.read8 = s.mem.read8 := by rw [m44]
  have cpu45 : e.prog.evalInst (.logicalImm .W64 .AND (r 8) (r 8) 2) s45 = (put s45 8 (addr ((a.flags idx).toNat &&& 2))).advancePC := by
    change (put s45 8 (get s45 8 &&& 2)).advancePC = _;rw [x44,maskEq]
  obtain ⟨s46,h46,p45,x45,r45,m45⟩ := register ha h45 (by decide)
    (op:=.logicalImm .W64 .AND (r 8) (r 8) 2) rfl rfl rfl 8 (by decide) _ cpu45 [] (Event.mk.injEq .. |>.mpr ⟨h45.pc,h45.sp,rfl,rfl⟩)
  have b46 : s46.mem.read8 = s.mem.read8 := by rw [m45];exact b45
  obtain ⟨s47,h47,p46,m46,r46⟩ := cbz ha h46 (by decide) (j:=56) 8 40
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (hasFlag (a.flags idx) 1 = false)
    (by rw [x45];exact maskZero _)
  have b47 : s47.mem.read8 = s.mem.read8 := by rw [m46];exact b46
  exact ⟨_,
    h47,
    ((p44.join p45).join p46),
    b47,
    (by rw [r46 0, r45 0 (by decide) (by decide), r44 0 (by decide) (by decide), g0]),
    (by rw [r46 1, r45 1 (by decide) (by decide), r44 1 (by decide) (by decide), g1]),
    (by rw [r46 2, r45 2 (by decide) (by decide), r44 2 (by decide) (by decide), g2]),
    (by rw [r46 3, r45 3 (by decide) (by decide), r44 3 (by decide) (by decide), g3]),
    (by rw [r46 4, r45 4 (by decide) (by decide), r44 4 (by decide) (by decide), g4]),
    (by rw [r46 5, r45 5 (by decide) (by decide), r44 5 (by decide) (by decide), g5]),
    (by rw [r46 6, r45 6 (by decide) (by decide), r44 6 (by decide) (by decide), g6]),
    (by rw [r46 7, r45 7 (by decide) (by decide), r44 7 (by decide) (by decide), g7])⟩

end Lantern.Proofs.ARM64.ProcessInactivityUpdates
