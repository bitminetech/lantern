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
def addLog (e : Env) (a : Args) (idx : Nat) : List Event := [
    ev e 57 (rd (dest a idx) 8),
    ev e 58 (rd (a.config+192) 8),
    ev e 59,
    ev e 60,
    ev e 61]


theorem runAdd (ha : admitted e m a) (he : Entry m a)
    (read : Progress m a s.mem.read8 idx)
    (hi : idx < a.validators)
    (ok : biasPtr a ≠ 0)
    (h : Ready e 57 s)
    (g0 : get s 0 = addr (source a idx))
    (g1 : get s 1 = addr (biasPtr a))
    (g2 : get s 2 = addr (recovery a))
    (g3 : get s 3 = addr (a.out))
    (g4 : get s 4 = addr (current a))
    (g5 : get s 5 = addr (atFlag a idx))
    (g6 : get s 6 = addr (dest a idx))
    (g7 : get s 7 = addr (a.validators - idx)) :
    ∃ t, Ready e (if 2^64 ≤ (a.scores idx).toNat+a.bias.toNat then 80 else 62) t ∧
      Segment e s t (addLog e a idx) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (source a idx) ∧
      get t 1 = addr (biasPtr a) ∧
      get t 2 = addr (recovery a) ∧
      get t 3 = addr (a.out) ∧
      get t 4 = addr (current a) ∧
      get t 5 = addr (atFlag a idx) ∧
      get t 6 = addr (dest a idx) ∧
      get t 7 = addr (a.validators - idx) ∧
      get t 8 = addr ((a.scores idx).toNat+a.bias.toNat) := by
  let s57 := s
  have h57 : Ready e 57 s57 := h
  have b57 : s57.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s58,h58,p57,x57,r57,m57⟩ := readAt ha h57 (by decide) 8 6 0 (by decide) rfl
    (inRead ha h57 (destSpan he hi).fit (destSpan he hi).rd)
    (by rw [g6];exact BitVec.add_zero _) ((a.scores idx).toNat) (by rw [b57];exact read.score hi)
  have b58 : s58.mem.read8 = s.mem.read8 := by rw [m57]
  obtain ⟨s59,h59,p58,x58,r58,m58⟩ := readAt ha h58 (by decide) 9 1 0 (by decide) rfl
    (inRead ha h58 (configSpan he (off:=192) (by decide)).fit (configSpan he (off:=192) (by decide)).rd)
    (by rw [r57 1 (by decide) (by decide),g1];rw [ptrOk ok];exact BitVec.add_zero _) (a.bias.toNat) (by rw [b58];exact (read.read (Nat.le_of_lt hi) (configSpan he (off:=192) (by decide)).toInput).trans he.bias)
  have b59 : s59.mem.read8 = s.mem.read8 := by rw [m58];exact b58
  have cpu59 : e.prog.evalInst (.addSubShift .W64 .ADD (r 8) (r 8) (r 9) .LSL 0) s59 = (put s59 8 (addr ((a.scores idx).toNat+a.bias.toNat))).advancePC := by
    change e.prog.evalInst (regOp .ADD (r 8) (r 8) (r 9)) s59 = _
    rw [addRegStep,r58 8 (by decide) (by decide),x57,x58]
    exact congrArg (fun w => (put s59 8 w).advancePC) ((BitVec.ofNat_add ((a.scores idx).toNat) (a.bias.toNat)).symm)
  obtain ⟨s60,h60,p59,x59,r59,m59⟩ := register ha h59 (by decide)
    (op:=.addSubShift .W64 .ADD (r 8) (r 8) (r 9) .LSL 0) rfl rfl rfl 8 (by decide) _ cpu59 [] (Event.mk.injEq .. |>.mpr ⟨h59.pc,h59.sp,rfl,rfl⟩)
  have b60 : s60.mem.read8 = s.mem.read8 := by rw [m59];exact b59
  obtain ⟨s61,h61,p60,flags60,m60,r60⟩ := compareStep ha h60 (by decide) 8 9 rfl
  have b61 : s61.mem.read8 = s.mem.read8 := by rw [m60];exact b60
  obtain ⟨s62,h62,p61,m61,r61⟩ := branch ha h61 (by decide) (j:=80) .CC 76
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (2^64 ≤ (a.scores idx).toNat+a.bias.toNat)
    (by rw [flags60,subZero,x59,r59 9 (by decide) (by decide),x58,addrVal a.bias.toNat_lt];exact carry (a.scores idx) a.bias)
  have b62 : s62.mem.read8 = s.mem.read8 := by rw [m61];exact b61
  exact ⟨_,
    h62,
    ((((p57.join p58).join p59).join p60).join p61),
    b62,
    (by rw [r61 0, r60 0, r59 0 (by decide) (by decide), r58 0 (by decide) (by decide), r57 0 (by decide) (by decide), g0]),
    (by rw [r61 1, r60 1, r59 1 (by decide) (by decide), r58 1 (by decide) (by decide), r57 1 (by decide) (by decide), g1]),
    (by rw [r61 2, r60 2, r59 2 (by decide) (by decide), r58 2 (by decide) (by decide), r57 2 (by decide) (by decide), g2]),
    (by rw [r61 3, r60 3, r59 3 (by decide) (by decide), r58 3 (by decide) (by decide), r57 3 (by decide) (by decide), g3]),
    (by rw [r61 4, r60 4, r59 4 (by decide) (by decide), r58 4 (by decide) (by decide), r57 4 (by decide) (by decide), g4]),
    (by rw [r61 5, r60 5, r59 5 (by decide) (by decide), r58 5 (by decide) (by decide), r57 5 (by decide) (by decide), g5]),
    (by rw [r61 6, r60 6, r59 6 (by decide) (by decide), r58 6 (by decide) (by decide), r57 6 (by decide) (by decide), g6]),
    (by rw [r61 7, r60 7, r59 7 (by decide) (by decide), r58 7 (by decide) (by decide), r57 7 (by decide) (by decide), g7]),
    (by rw [r61 8, r60 8, x59])⟩

end Lantern.Proofs.ARM64.ProcessInactivityUpdates
