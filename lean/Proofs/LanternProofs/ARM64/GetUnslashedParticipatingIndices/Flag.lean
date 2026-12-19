import LanternProofs.ParticipationMatching
import LanternProofs.GetUnslashedParticipatingIndices
import LanternProofs.ARM64.GetUnslashedParticipatingIndices.Branches

namespace Lantern.Proofs.ARM64.GetUnslashedParticipatingIndices

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.GetUnslashedParticipatingIndices
open Lantern.Proofs.GetUnslashedParticipatingIndices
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


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {j : Nat}


private def shiftVal (x k : BitVec 64) : BitVec 64 :=
  (((shift32 (((x.truncate 32).zeroExtend 64).truncate 32) .LSR
    ((k.truncate 32).zeroExtend 64 |>.truncate 32).toNat).zeroExtend 64).truncate 32).zeroExtend 64

private theorem shiftBits {x k : Nat} (hx : x < 256) (hk : k < 8) :
    shiftVal (addr x) (addr k) = addr (x >>> k) := by
  have hs : x >>> k < 256 := Nat.lt_of_le_of_lt (Nat.shiftRight_le ..) hx
  apply BitVec.eq_of_toNat_eq
  simp only [shiftVal,shift32,BitVec.truncate,BitVec.zeroExtend,BitVec.toNat_setWidth,
    BitVec.toNat_ushiftRight,addrVal (show x < 2^64 by omega),addrVal (show k < 2^64 by omega),
    addrVal (show x >>> k < 2^64 by omega),Nat.mod_eq_of_lt (show x < 2^32 by omega),
    Nat.mod_eq_of_lt (show k < 2^32 by omega),Nat.mod_eq_of_lt (show x < 2^64 by omega),
    Nat.mod_eq_of_lt (show k < 2^64 by omega),Nat.mod_eq_of_lt (show k < 32 by omega),
    Nat.mod_eq_of_lt (show x >>> k < 2^32 by omega),Nat.mod_eq_of_lt (show x >>> k < 2^64 by omega)]

def flagLog (e : Env) (a : Args) (idx : Nat) : List Event := [
    ev e 46 (rd (atFlag a idx) 1),
    ev e 47,
    ev e 48,
    ev e 49]


theorem runFlag (ha : admitted e m a) (he : Entry m a)
    (read : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s.mem.read8)
    (hi : idx < a.validators)
    (h : Ready e 46 s)
    (g0 : get s 0 = addr (source a idx))
    (g1 : get s 1 = addr (atFlag a idx))
    (g2 : get s 2 = addr (a.epoch))
    (g3 : get s 3 = addr (a.bit))
    (g4 : get s 4 = addr (a.out))
    (g5 : get s 5 = addr (a.validators))
    (g6 : get s 6 = addr (idx))
    (g7 : get s 7 = addr (j)) :
    ∃ t, Ready e (if ¬ ((flags m a idx >>> a.bit) &&& 1) = 1 then 54 else 50) t ∧
      Segment e s t (flagLog e a idx) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (source a idx) ∧
      get t 1 = addr (atFlag a idx) ∧
      get t 2 = addr (a.epoch) ∧
      get t 3 = addr (a.bit) ∧
      get t 4 = addr (a.out) ∧
      get t 5 = addr (a.validators) ∧
      get t 6 = addr (idx) ∧
      get t 7 = addr (j) := by
  let s46 := s
  have h46 : Ready e 46 s46 := h
  have b46 : s46.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s47,h47,p46,x46,r46,m46⟩ := readOne ha h46 (by decide) 8 1 0 (by decide) rfl
    (flagSpan he hi).fit (flagSpan he hi).rd
    (by rw [g1];exact BitVec.add_zero _) (flags m a idx) (by rw [b46];exact (read.read he (flagSpan he hi)).trans (byteEq _ _))
  have b47 : s47.mem.read8 = s.mem.read8 := by rw [m46]
  have cpu47 : e.prog.evalInst (.dataProc2 .W32 .LSRV (r 8) (r 8) (r 3)) s47 = (put s47 8 (addr (flags m a idx >>> a.bit))).advancePC := by
    change (put s47 8 (shiftVal (get s47 8) (get s47 3))).advancePC = _
    rw [x46,r46 3 (by decide) (by decide),g3,shiftBits (x:=flags m a idx) (byteAt m (atFlag a idx)).toBitVec.isLt he.bitLt]
  obtain ⟨s48,h48,p47,x47,r47,m47⟩ := register ha h47 (by decide)
    (op:=.dataProc2 .W32 .LSRV (r 8) (r 8) (r 3)) rfl rfl rfl 8 (by decide) _ cpu47 [] (Event.mk.injEq .. |>.mpr ⟨h47.pc,h47.sp,rfl,rfl⟩)
  have b48 : s48.mem.read8 = s.mem.read8 := by rw [m47];exact b47
  have cpu48 : e.prog.evalInst (.logicalImm .W64 .AND (r 8) (r 8) 1) s48 = (put s48 8 (addr ((flags m a idx >>> a.bit) &&& 1))).advancePC := by
    change (put s48 8 (get s48 8 &&& 1)).advancePC = _;rw [x47,maskEq]
  obtain ⟨s49,h49,p48,x48,r48,m48⟩ := register ha h48 (by decide)
    (op:=.logicalImm .W64 .AND (r 8) (r 8) 1) rfl rfl rfl 8 (by decide) _ cpu48 [] (Event.mk.injEq .. |>.mpr ⟨h48.pc,h48.sp,rfl,rfl⟩)
  have b49 : s49.mem.read8 = s.mem.read8 := by rw [m48];exact b48
  obtain ⟨s50,h50,p49,m49,r49⟩ := cbz ha h49 (by decide) (j:=54) 8 20
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (¬ ((flags m a idx >>> a.bit) &&& 1) = 1)
    (by rw [x48];exact maskZero)
  have b50 : s50.mem.read8 = s.mem.read8 := by rw [m49];exact b49
  exact ⟨_,
    h50,
    (((p46.join p47).join p48).join p49),
    b50,
    (by rw [r49 0, r48 0 (by decide) (by decide), r47 0 (by decide) (by decide), r46 0 (by decide) (by decide), g0]),
    (by rw [r49 1, r48 1 (by decide) (by decide), r47 1 (by decide) (by decide), r46 1 (by decide) (by decide), g1]),
    (by rw [r49 2, r48 2 (by decide) (by decide), r47 2 (by decide) (by decide), r46 2 (by decide) (by decide), g2]),
    (by rw [r49 3, r48 3 (by decide) (by decide), r47 3 (by decide) (by decide), r46 3 (by decide) (by decide), g3]),
    (by rw [r49 4, r48 4 (by decide) (by decide), r47 4 (by decide) (by decide), r46 4 (by decide) (by decide), g4]),
    (by rw [r49 5, r48 5 (by decide) (by decide), r47 5 (by decide) (by decide), r46 5 (by decide) (by decide), g5]),
    (by rw [r49 6, r48 6 (by decide) (by decide), r47 6 (by decide) (by decide), r46 6 (by decide) (by decide), g6]),
    (by rw [r49 7, r48 7 (by decide) (by decide), r47 7 (by decide) (by decide), r46 7 (by decide) (by decide), g7])⟩

end Lantern.Proofs.ARM64.GetUnslashedParticipatingIndices
