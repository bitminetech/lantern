import LanternProofs.PartialSweepAmounts
import LanternProofs.GetPendingPartialWithdrawals
import LanternProofs.ARM64.GetPendingPartialWithdrawals.Flags

namespace Lantern.Proofs.ARM64.GetPendingPartialWithdrawals

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.GetPendingPartialWithdrawals
open Lantern.Proofs.GetPendingPartialWithdrawals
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
    ev e 48 (rd (cursor a j+64) 8),
    ev e 49,
    ev e 50,
    ev e 51]


theorem runPA (ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem.read8 ws next k) (small : ws.size ≤ limit a)
    {w : Withdrawal} (row : (prior m a)[j]? = some w)
    (h : Ready e 48 s)
    (g0 : get s 0 = addr (a.state))
    (g2 : get s 2 = addr (a.prior))
    (g4 : get s 4 = addr (a.out))
    (g11 : get s 11 = addr (a.used))
    (g9 : get s 9 = addr (field a))
    (g10 : get s 10 = addr (a.validators))
    (g12 : get s 12 = addr (a.queued))
    (g13 : get s 13 = addr (epoch a))
    (g5 : get s 5 = addr (pending a k))
    (g7 : get s 7 = addr (idx))
    (g1 : get s 1 = addr (sum.toNat))
    (g3 : get s 3 = addr (cursor a j))
    (g6 : get s 6 = addr (n+1)) :
    ∃ t, Ready e (if 2^64 ≤ sum.toNat+w.amount.toNat then 168 else 52) t ∧
      Segment e s t (paLog e a j) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 2 = addr (a.prior) ∧
      get t 4 = addr (a.out) ∧
      get t 11 = addr (a.used) ∧
      get t 9 = addr (field a) ∧
      get t 10 = addr (a.validators) ∧
      get t 12 = addr (a.queued) ∧
      get t 13 = addr (epoch a) ∧
      get t 5 = addr (pending a k) ∧
      get t 7 = addr (idx) ∧
      get t 1 = addr (sum.toNat+w.amount.toNat) ∧
      get t 3 = addr (cursor a j) ∧
      get t 6 = addr (n+1) := by
  let s48 := s
  have h48 : Ready e 48 s48 := h
  have b48 : s48.mem.read8 = s.mem.read8 := rfl
  have hk := pub.done.1
  have read := frame pub small
  have ahead := priorRow row
  obtain ⟨s49,h49,p48,x48,r48,m48⟩ := readAt ha h48 (by decide) 8 3 64 (by decide) rfl
    (inRead ha h48 (priorAligned he ahead.1 (off:=64) (by decide) (by decide)).fit (priorAligned he ahead.1 (off:=64) (by decide) (by decide)).rd)
    (by rw [g3];exact (BitVec.ofNat_add (cursor a j) 64).symm) (w.amount.toNat) (by rw [b48];exact (read.read he (priorAligned he ahead.1 (off:=64) (by decide) (by decide)).toInput).trans ahead.2.2)
  have b49 : s49.mem.read8 = s.mem.read8 := by rw [m48]
  have cpu49 : e.prog.evalInst (.addSubShift .W64 .ADD (r 1) (r 1) (r 8) .LSL 0) s49 = (put s49 1 (addr (sum.toNat+w.amount.toNat))).advancePC := by
    change e.prog.evalInst (regOp .ADD (r 1) (r 1) (r 8)) s49 = _
    rw [addRegStep,r48 1 (by decide) (by decide),g1,x48]
    exact congrArg (fun w => (put s49 1 w).advancePC) ((BitVec.ofNat_add (sum.toNat) (w.amount.toNat)).symm)
  obtain ⟨s50,h50,p49,x49,r49,m49⟩ := register ha h49 (by decide)
    (op:=.addSubShift .W64 .ADD (r 1) (r 1) (r 8) .LSL 0) rfl rfl rfl 1 (by decide) _ cpu49 [] (Event.mk.injEq .. |>.mpr ⟨h49.pc,h49.sp,rfl,rfl⟩)
  have b50 : s50.mem.read8 = s.mem.read8 := by rw [m49];exact b49
  obtain ⟨s51,h51,p50,flags50,m50,r50⟩ := compareStep ha h50 (by decide) 1 8 rfl
  have b51 : s51.mem.read8 = s.mem.read8 := by rw [m50];exact b50
  obtain ⟨s52,h52,p51,m51,r51⟩ := branch ha h51 (by decide) (j:=168) .CC 468
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (2^64 ≤ sum.toNat+w.amount.toNat)
    (by rw [flags50,subZero,x49,r49 8 (by decide) (by decide),x48];exact carry _ _)
  have b52 : s52.mem.read8 = s.mem.read8 := by rw [m51];exact b51
  exact ⟨_,
    h52,
    (((p48.join p49).join p50).join p51),
    b52,
    (by rw [r51 0, r50 0, r49 0 (by decide) (by decide), r48 0 (by decide) (by decide), g0]),
    (by rw [r51 2, r50 2, r49 2 (by decide) (by decide), r48 2 (by decide) (by decide), g2]),
    (by rw [r51 4, r50 4, r49 4 (by decide) (by decide), r48 4 (by decide) (by decide), g4]),
    (by rw [r51 11, r50 11, r49 11 (by decide) (by decide), r48 11 (by decide) (by decide), g11]),
    (by rw [r51 9, r50 9, r49 9 (by decide) (by decide), r48 9 (by decide) (by decide), g9]),
    (by rw [r51 10, r50 10, r49 10 (by decide) (by decide), r48 10 (by decide) (by decide), g10]),
    (by rw [r51 12, r50 12, r49 12 (by decide) (by decide), r48 12 (by decide) (by decide), g12]),
    (by rw [r51 13, r50 13, r49 13 (by decide) (by decide), r48 13 (by decide) (by decide), g13]),
    (by rw [r51 5, r50 5, r49 5 (by decide) (by decide), r48 5 (by decide) (by decide), g5]),
    (by rw [r51 7, r50 7, r49 7 (by decide) (by decide), r48 7 (by decide) (by decide), g7]),
    (by rw [r51 1, r50 1, x49]),
    (by rw [r51 3, r50 3, r49 3 (by decide) (by decide), r48 3 (by decide) (by decide), g3]),
    (by rw [r51 6, r50 6, r49 6 (by decide) (by decide), r48 6 (by decide) (by decide), g6])⟩

end Lantern.Proofs.ARM64.GetPendingPartialWithdrawals
