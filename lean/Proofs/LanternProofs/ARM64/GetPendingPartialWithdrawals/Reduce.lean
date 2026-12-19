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

def reduceLog (e : Env) (a : Args) (k : Nat) : List Event := [
    ev e 92,
    ev e 93 (rd (pending a k+8) 8),
    ev e 94,
    ev e 95]


theorem runReduce (ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem.read8 ws next k) (small : ws.size ≤ limit a)
    (hq : k < a.queued)
    {amount : UInt64}
    (more : 32000000000 < amount.toNat)
    (h : Ready e 92 s)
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
    (g1 : get s 1 = addr (amount.toNat))
    (g3 : get s 3 = addr (source a idx))
    (g6 : get s 6 = addr (32000000000)) :
    ∃ t, Ready e (if (amount-32000000000).toNat ≤ requested m a k then 97 else 96) t ∧
      Segment e s t (reduceLog e a k) ∧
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
      get t 1 = addr ((amount-32000000000).toNat) ∧
      get t 3 = addr (source a idx) ∧
      get t 8 = addr (requested m a k) := by
  let s92 := s
  have h92 : Ready e 92 s92 := h
  have b92 : s92.mem.read8 = s.mem.read8 := rfl
  have hk := pub.done.1
  have read := frame pub small
  have cpu92 : e.prog.evalInst (.addSubShift .W64 .SUB (r 1) (r 1) (r 6) .LSL 0) s92 = (put s92 1 (addr ((amount-32000000000).toNat))).advancePC := by
    change e.prog.evalInst (regOp .SUB (r 1) (r 1) (r 6)) s92 = _;rw [subRegStep,g1,g6,lessWord more]
  obtain ⟨s93,h93,p92,x92,r92,m92⟩ := register ha h92 (by decide)
    (op:=.addSubShift .W64 .SUB (r 1) (r 1) (r 6) .LSL 0) rfl rfl rfl 1 (by decide) _ cpu92 [] (Event.mk.injEq .. |>.mpr ⟨h92.pc,h92.sp,rfl,rfl⟩)
  have b93 : s93.mem.read8 = s.mem.read8 := by rw [m92]
  obtain ⟨s94,h94,p93,x93,r93,m93⟩ := readAt ha h93 (by decide) 8 5 8 (by decide) rfl
    (inRead ha h93 (pendingSpan he hq (off:=8) (by decide) (by decide)).fit (pendingSpan he hq (off:=8) (by decide) (by decide)).rd)
    (by rw [r92 5 (by decide) (by decide),g5];exact (BitVec.ofNat_add (pending a k) 8).symm) (requested m a k) (by rw [b93];exact (read.read he (pendingSpan he hq (off:=8) (by decide) (by decide)).toInput).trans rfl)
  have b94 : s94.mem.read8 = s.mem.read8 := by rw [m93];exact b93
  obtain ⟨s95,h95,p94,flags94,m94,r94⟩ := compareStep ha h94 (by decide) 8 1 rfl
  have b95 : s95.mem.read8 = s.mem.read8 := by rw [m94];exact b94
  obtain ⟨s96,h96,p95,m95,r95⟩ := branch ha h95 (by decide) (j:=97) .CS 8
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl ((amount-32000000000).toNat ≤ requested m a k)
    (by rw [flags94];simp only [ConditionHolds,subC,Bool.not_eq_true,decide_eq_true_eq,decide_eq_false_iff_not,Nat.not_le];rw [x93,addrVal (show requested m a k < 2^64 from GetIndexForNewBuilder.u64At_lt _ _),r93 1 (by decide) (by decide),x92,addrVal (UInt64.toNat_lt _)])
  have b96 : s96.mem.read8 = s.mem.read8 := by rw [m95];exact b95
  exact ⟨_,
    h96,
    (((p92.join p93).join p94).join p95),
    b96,
    (by rw [r95 0, r94 0, r93 0 (by decide) (by decide), r92 0 (by decide) (by decide), g0]),
    (by rw [r95 2, r94 2, r93 2 (by decide) (by decide), r92 2 (by decide) (by decide), g2]),
    (by rw [r95 4, r94 4, r93 4 (by decide) (by decide), r92 4 (by decide) (by decide), g4]),
    (by rw [r95 11, r94 11, r93 11 (by decide) (by decide), r92 11 (by decide) (by decide), g11]),
    (by rw [r95 9, r94 9, r93 9 (by decide) (by decide), r92 9 (by decide) (by decide), g9]),
    (by rw [r95 10, r94 10, r93 10 (by decide) (by decide), r92 10 (by decide) (by decide), g10]),
    (by rw [r95 12, r94 12, r93 12 (by decide) (by decide), r92 12 (by decide) (by decide), g12]),
    (by rw [r95 13, r94 13, r93 13 (by decide) (by decide), r92 13 (by decide) (by decide), g13]),
    (by rw [r95 5, r94 5, r93 5 (by decide) (by decide), r92 5 (by decide) (by decide), g5]),
    (by rw [r95 7, r94 7, r93 7 (by decide) (by decide), r92 7 (by decide) (by decide), g7]),
    (by rw [r95 1, r94 1, r93 1 (by decide) (by decide), x92]),
    (by rw [r95 3, r94 3, r93 3 (by decide) (by decide), r92 3 (by decide) (by decide), g3]),
    (by rw [r95 8, r94 8, x93])⟩

end Lantern.Proofs.ARM64.GetPendingPartialWithdrawals
