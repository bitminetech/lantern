import LanternProofs.ValidatorSweepMatching
import LanternProofs.GetValidatorsSweepWithdrawals
import LanternProofs.ARM64.GetValidatorsSweepWithdrawals.Flags

namespace Lantern.Proofs.ARM64.GetValidatorsSweepWithdrawals

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.GetValidatorsSweepWithdrawals
open Lantern.Proofs.GetValidatorsSweepWithdrawals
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


open Lantern.Reference.GetBuilderWithdrawals (listBytes maxCount)
open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero)
open Lantern.Reference.GetIndexForNewBuilder (u64At_lt)
open EthLib.Consensus (Withdrawal)
variable {ws : Array Withdrawal} {next : UInt64} {sum : UInt64} {j : Nat}

def paLog (e : Env) (a : Args) (j : Nat) : List Event := [
    ev e 44 (rd (cursor a j+64) 8),
    ev e 45,
    ev e 46,
    ev e 47]


theorem runPA (ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem.read8 ws next k) (small : ws.size ≤ limit a)
    {w : Withdrawal} (row : (prior m a)[j]? = some w)
    (h : Ready e 44 s)
    (g0 : get s 0 = addr (a.state))
    (g2 : get s 2 = addr (a.prior))
    (g4 : get s 4 = addr (a.out))
    (g11 : get s 11 = addr (a.used))
    (g9 : get s 9 = addr (field a))
    (g10 : get s 10 = addr (a.validators))
    (g12 : get s 12 = addr (maximum a))
    (g13 : get s 13 = addr (epoch a))
    (g5 : get s 5 = addr (idx))
    (g7 : get s 7 = addr ((named idx).toNat))
    (g1 : get s 1 = addr (sum.toNat))
    (g3 : get s 3 = addr (cursor a j))
    (g6 : get s 6 = addr (n+1)) :
    ∃ t, Ready e (if 2^64 ≤ sum.toNat+w.amount.toNat then 173 else 48) t ∧
      Segment e s t (paLog e a j) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 2 = addr (a.prior) ∧
      get t 4 = addr (a.out) ∧
      get t 11 = addr (a.used) ∧
      get t 9 = addr (field a) ∧
      get t 10 = addr (a.validators) ∧
      get t 12 = addr (maximum a) ∧
      get t 13 = addr (epoch a) ∧
      get t 5 = addr (idx) ∧
      get t 7 = addr ((named idx).toNat) ∧
      get t 1 = addr (sum.toNat+w.amount.toNat) ∧
      get t 3 = addr (cursor a j) ∧
      get t 6 = addr (n+1) := by
  let s44 := s
  have h44 : Ready e 44 s44 := h
  have b44 : s44.mem.read8 = s.mem.read8 := rfl
  have hk := pub.done.1
  have read := frame pub small
  have ahead := priorRow row
  obtain ⟨s45,h45,p44,x44,r44,m44⟩ := readAt ha h44 (by decide) 8 3 64 (by decide) rfl
    (inRead ha h44 (priorAligned he ahead.1 (off:=64) (by decide) (by decide)).fit (priorAligned he ahead.1 (off:=64) (by decide) (by decide)).rd)
    (by rw [g3];exact (BitVec.ofNat_add (cursor a j) 64).symm) (w.amount.toNat) (by rw [b44];exact (read.read he (priorAligned he ahead.1 (off:=64) (by decide) (by decide)).toInput).trans ahead.2.2)
  have b45 : s45.mem.read8 = s.mem.read8 := by rw [m44]
  have cpu45 : e.prog.evalInst (.addSubShift .W64 .ADD (r 1) (r 1) (r 8) .LSL 0) s45 = (put s45 1 (addr (sum.toNat+w.amount.toNat))).advancePC := by
    change e.prog.evalInst (regOp .ADD (r 1) (r 1) (r 8)) s45 = _
    rw [addRegStep,r44 1 (by decide) (by decide),g1,x44]
    exact congrArg (fun w => (put s45 1 w).advancePC) ((BitVec.ofNat_add (sum.toNat) (w.amount.toNat)).symm)
  obtain ⟨s46,h46,p45,x45,r45,m45⟩ := register ha h45 (by decide)
    (op:=.addSubShift .W64 .ADD (r 1) (r 1) (r 8) .LSL 0) rfl rfl rfl 1 (by decide) _ cpu45 [] (Event.mk.injEq .. |>.mpr ⟨h45.pc,h45.sp,rfl,rfl⟩)
  have b46 : s46.mem.read8 = s.mem.read8 := by rw [m45];exact b45
  obtain ⟨s47,h47,p46,flags46,m46,r46⟩ := compareStep ha h46 (by decide) 1 8 rfl
  have b47 : s47.mem.read8 = s.mem.read8 := by rw [m46];exact b46
  obtain ⟨s48,h48,p47,m47,r47⟩ := branch ha h47 (by decide) (j:=173) .CC 504
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (2^64 ≤ sum.toNat+w.amount.toNat)
    (by rw [flags46,subZero,x45,r45 8 (by decide) (by decide),x44];exact carry _ _)
  have b48 : s48.mem.read8 = s.mem.read8 := by rw [m47];exact b47
  exact ⟨_,
    h48,
    (((p44.join p45).join p46).join p47),
    b48,
    (by rw [r47 0, r46 0, r45 0 (by decide) (by decide), r44 0 (by decide) (by decide), g0]),
    (by rw [r47 2, r46 2, r45 2 (by decide) (by decide), r44 2 (by decide) (by decide), g2]),
    (by rw [r47 4, r46 4, r45 4 (by decide) (by decide), r44 4 (by decide) (by decide), g4]),
    (by rw [r47 11, r46 11, r45 11 (by decide) (by decide), r44 11 (by decide) (by decide), g11]),
    (by rw [r47 9, r46 9, r45 9 (by decide) (by decide), r44 9 (by decide) (by decide), g9]),
    (by rw [r47 10, r46 10, r45 10 (by decide) (by decide), r44 10 (by decide) (by decide), g10]),
    (by rw [r47 12, r46 12, r45 12 (by decide) (by decide), r44 12 (by decide) (by decide), g12]),
    (by rw [r47 13, r46 13, r45 13 (by decide) (by decide), r44 13 (by decide) (by decide), g13]),
    (by rw [r47 5, r46 5, r45 5 (by decide) (by decide), r44 5 (by decide) (by decide), g5]),
    (by rw [r47 7, r46 7, r45 7 (by decide) (by decide), r44 7 (by decide) (by decide), g7]),
    (by rw [r47 1, r46 1, x45]),
    (by rw [r47 3, r46 3, r45 3 (by decide) (by decide), r44 3 (by decide) (by decide), g3]),
    (by rw [r47 6, r46 6, r45 6 (by decide) (by decide), r44 6 (by decide) (by decide), g6])⟩

end Lantern.Proofs.ARM64.GetValidatorsSweepWithdrawals
