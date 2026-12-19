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

def boundLog (e : Env) (a : Args) : List Event := [
    ev e 25 (rd (a.out+8) 8),
    ev e 26,
    ev e 27]


theorem runBound (ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem.read8 ws next k) (small : ws.size ≤ limit a)
    (h : Ready e 25 s)
    (g0 : get s 0 = addr (a.state))
    (g2 : get s 2 = addr (a.prior))
    (g4 : get s 4 = addr (a.out))
    (g11 : get s 11 = addr (a.used))
    (g9 : get s 9 = addr (field a))
    (g10 : get s 10 = addr (a.validators))
    (g12 : get s 12 = addr (maximum a))
    (g13 : get s 13 = addr (epoch a))
    (g5 : get s 5 = addr (idx)) :
    ∃ t, Ready e (if maximum a ≤ k then 165 else 28) t ∧
      Segment e s t (boundLog e a) ∧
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
      get t 8 = addr (k) := by
  let s25 := s
  have h25 : Ready e 25 s25 := h
  have b25 : s25.mem.read8 = s.mem.read8 := rfl
  have hk := pub.done.1
  have read := frame pub small
  obtain ⟨s26,h26,p25,x25,r25,m25⟩ := readAt ha h25 (by decide) 8 4 8 (by decide) rfl
    (readOut ha h25 (outSpan he (off:=8) (by decide) (by decide)))
    (by rw [g4];exact (BitVec.ofNat_add (a.out) 8).symm) (k) (by rw [b25];exact pub.done.2)
  have b26 : s26.mem.read8 = s.mem.read8 := by rw [m25]
  obtain ⟨s27,h27,p26,flags26,m26,r26⟩ := compareStep ha h26 (by decide) 8 12 rfl
  have b27 : s27.mem.read8 = s.mem.read8 := by rw [m26];exact b26
  obtain ⟨s28,h28,p27,m27,r27⟩ := branch ha h27 (by decide) (j:=165) .CS 552
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (maximum a ≤ k)
    (by rw [flags26];simp only [ConditionHolds,subC,Bool.not_eq_true,decide_eq_true_eq,decide_eq_false_iff_not,Nat.not_le];rw [x25,addrVal hk,r25 12 (by decide) (by decide),g12,addrVal (maxLt a)])
  have b28 : s28.mem.read8 = s.mem.read8 := by rw [m27];exact b27
  exact ⟨_,
    h28,
    ((p25.join p26).join p27),
    b28,
    (by rw [r27 0, r26 0, r25 0 (by decide) (by decide), g0]),
    (by rw [r27 2, r26 2, r25 2 (by decide) (by decide), g2]),
    (by rw [r27 4, r26 4, r25 4 (by decide) (by decide), g4]),
    (by rw [r27 11, r26 11, r25 11 (by decide) (by decide), g11]),
    (by rw [r27 9, r26 9, r25 9 (by decide) (by decide), g9]),
    (by rw [r27 10, r26 10, r25 10 (by decide) (by decide), g10]),
    (by rw [r27 12, r26 12, r25 12 (by decide) (by decide), g12]),
    (by rw [r27 13, r26 13, r25 13 (by decide) (by decide), g13]),
    (by rw [r27 5, r26 5, r25 5 (by decide) (by decide), g5]),
    (by rw [r27 8, r26 8, x25])⟩

end Lantern.Proofs.ARM64.GetValidatorsSweepWithdrawals
