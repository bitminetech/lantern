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

def boundLog (e : Env) (a : Args) : List Event := [
    ev e 26 (rd (a.out+8) 8),
    ev e 27,
    ev e 28]


theorem runBound (ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem.read8 ws next k) (small : ws.size ≤ limit a)
    (h : Ready e 26 s)
    (g0 : get s 0 = addr (a.state))
    (g2 : get s 2 = addr (a.prior))
    (g4 : get s 4 = addr (a.out))
    (g11 : get s 11 = addr (a.used))
    (g9 : get s 9 = addr (field a))
    (g10 : get s 10 = addr (a.validators))
    (g12 : get s 12 = addr (a.queued))
    (g13 : get s 13 = addr (epoch a))
    (g5 : get s 5 = addr (pending a k)) :
    ∃ t, Ready e (if a.queued ≤ k then 160 else 29) t ∧
      Segment e s t (boundLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 2 = addr (a.prior) ∧
      get t 4 = addr (a.out) ∧
      get t 11 = addr (a.used) ∧
      get t 9 = addr (field a) ∧
      get t 10 = addr (a.validators) ∧
      get t 12 = addr (a.queued) ∧
      get t 13 = addr (epoch a) ∧
      get t 5 = addr (pending a k) := by
  let s26 := s
  have h26 : Ready e 26 s26 := h
  have b26 : s26.mem.read8 = s.mem.read8 := rfl
  have hk := pub.done.1
  have read := frame pub small
  obtain ⟨s27,h27,p26,x26,r26,m26⟩ := readAt ha h26 (by decide) 8 4 8 (by decide) rfl
    (readOut ha h26 (outSpan he (off:=8) (by decide) (by decide)))
    (by rw [g4];exact (BitVec.ofNat_add (a.out) 8).symm) (k) (by rw [b26];exact pub.done.2)
  have b27 : s27.mem.read8 = s.mem.read8 := by rw [m26]
  obtain ⟨s28,h28,p27,flags27,m27,r27⟩ := compareStep ha h27 (by decide) 8 12 rfl
  have b28 : s28.mem.read8 = s.mem.read8 := by rw [m27];exact b27
  obtain ⟨s29,h29,p28,m28,r28⟩ := branch ha h28 (by decide) (j:=160) .CS 528
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (a.queued ≤ k)
    (by rw [flags27];simp only [ConditionHolds,subC,Bool.not_eq_true,decide_eq_true_eq,decide_eq_false_iff_not,Nat.not_le];rw [x26,addrVal hk,r26 12 (by decide) (by decide),g12,addrVal he.queuedLt])
  have b29 : s29.mem.read8 = s.mem.read8 := by rw [m28];exact b28
  exact ⟨_,
    h29,
    ((p26.join p27).join p28),
    b29,
    (by rw [r28 0, r27 0, r26 0 (by decide) (by decide), g0]),
    (by rw [r28 2, r27 2, r26 2 (by decide) (by decide), g2]),
    (by rw [r28 4, r27 4, r26 4 (by decide) (by decide), g4]),
    (by rw [r28 11, r27 11, r26 11 (by decide) (by decide), g11]),
    (by rw [r28 9, r27 9, r26 9 (by decide) (by decide), g9]),
    (by rw [r28 10, r27 10, r26 10 (by decide) (by decide), g10]),
    (by rw [r28 12, r27 12, r26 12 (by decide) (by decide), g12]),
    (by rw [r28 13, r27 13, r26 13 (by decide) (by decide), g13]),
    (by rw [r28 5, r27 5, r26 5 (by decide) (by decide), g5])⟩

end Lantern.Proofs.ARM64.GetPendingPartialWithdrawals
