import LanternProofs.BuilderSweepArithmetic
import LanternProofs.GetBuildersSweepWithdrawals
import LanternProofs.ARM64.GetBuildersSweepWithdrawals.Flags

namespace Lantern.Proofs.ARM64.GetBuildersSweepWithdrawals

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.GetBuildersSweepWithdrawals
open Lantern.Proofs.GetBuildersSweepWithdrawals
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
open Lantern.Reference.GetIndexForNewBuilder (buildersOffset u64At_lt)
open EthLib.Consensus (Withdrawal)
variable {ws : Array Withdrawal} {next : UInt64} {sum : UInt64} {j : Nat}

def boundLog (e : Env) (a : Args) : List Event := [
    ev e 22 (rd (a.out+8) 8),
    ev e 23,
    ev e 24]


theorem runBound (ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem.read8 ws next k) (small : ws.size ≤ limit a)
    (h : Ready e 22 s)
    (g0 : get s 0 = addr (a.state))
    (g2 : get s 2 = addr (a.prior))
    (g4 : get s 4 = addr (a.out))
    (g11 : get s 11 = addr (a.used))
    (g9 : get s 9 = addr (field a))
    (g10 : get s 10 = addr (a.builders))
    (g12 : get s 12 = addr (maximum a))
    (g13 : get s 13 = addr (epoch a))
    (g5 : get s 5 = addr (idx)) :
    ∃ t, Ready e (if maximum a ≤ k then 140 else 25) t ∧
      Segment e s t (boundLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 2 = addr (a.prior) ∧
      get t 4 = addr (a.out) ∧
      get t 11 = addr (a.used) ∧
      get t 9 = addr (field a) ∧
      get t 10 = addr (a.builders) ∧
      get t 12 = addr (maximum a) ∧
      get t 13 = addr (epoch a) ∧
      get t 5 = addr (idx) ∧
      get t 8 = addr (k) := by
  let s22 := s
  have h22 : Ready e 22 s22 := h
  have b22 : s22.mem.read8 = s.mem.read8 := rfl
  have hk := pub.done.1
  have read := frame pub small
  obtain ⟨s23,h23,p22,x22,r22,m22⟩ := readAt ha h22 (by decide) 8 4 8 (by decide) rfl
    (readOut ha h22 (outSpan he (off:=8) (by decide) (by decide)))
    (by rw [g4];exact (BitVec.ofNat_add (a.out) 8).symm) (k) (by rw [b22];exact pub.done.2)
  have b23 : s23.mem.read8 = s.mem.read8 := by rw [m22]
  obtain ⟨s24,h24,p23,flags23,m23,r23⟩ := compareStep ha h23 (by decide) 8 12 rfl
  have b24 : s24.mem.read8 = s.mem.read8 := by rw [m23];exact b23
  obtain ⟨s25,h25,p24,m24,r24⟩ := branch ha h24 (by decide) (j:=140) .CS 464
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (maximum a ≤ k)
    (by rw [flags23];simp only [ConditionHolds,subC,Bool.not_eq_true,decide_eq_true_eq,decide_eq_false_iff_not,Nat.not_le];rw [x22,addrVal hk,r22 12 (by decide) (by decide),g12,addrVal (maxLt a)])
  have b25 : s25.mem.read8 = s.mem.read8 := by rw [m24];exact b24
  exact ⟨_,
    h25,
    ((p22.join p23).join p24),
    b25,
    (by rw [r24 0, r23 0, r22 0 (by decide) (by decide), g0]),
    (by rw [r24 2, r23 2, r22 2 (by decide) (by decide), g2]),
    (by rw [r24 4, r23 4, r22 4 (by decide) (by decide), g4]),
    (by rw [r24 11, r23 11, r22 11 (by decide) (by decide), g11]),
    (by rw [r24 9, r23 9, r22 9 (by decide) (by decide), g9]),
    (by rw [r24 10, r23 10, r22 10 (by decide) (by decide), g10]),
    (by rw [r24 12, r23 12, r22 12 (by decide) (by decide), g12]),
    (by rw [r24 13, r23 13, r22 13 (by decide) (by decide), g13]),
    (by rw [r24 5, r23 5, r22 5 (by decide) (by decide), g5]),
    (by rw [r24 8, r23 8, x22])⟩

end Lantern.Proofs.ARM64.GetBuildersSweepWithdrawals
