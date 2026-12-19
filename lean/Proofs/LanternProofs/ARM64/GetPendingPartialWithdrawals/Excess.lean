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

def excessLog (e : Env) (_a : Args) : List Event := [
    ev e 90,
    ev e 91]


theorem runExcess (ha : admitted e m a) (_he : Entry m a)
    (pub : Published m a s.mem.read8 ws next k) (small : ws.size ≤ limit a)
    {amount : UInt64}
    (h : Ready e 90 s)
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
    ∃ t, Ready e (if amount.toNat ≤ 32000000000 then 155 else 92) t ∧
      Segment e s t (excessLog e a) ∧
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
      get t 1 = addr (amount.toNat) ∧
      get t 3 = addr (source a idx) ∧
      get t 6 = addr (32000000000) := by
  let s90 := s
  have h90 : Ready e 90 s90 := h
  have b90 : s90.mem.read8 = s.mem.read8 := rfl
  have hk := pub.done.1
  have read := frame pub small
  obtain ⟨s91,h91,p90,flags90,m90,r90⟩ := compareStep ha h90 (by decide) 6 1 rfl
  have b91 : s91.mem.read8 = s.mem.read8 := by rw [m90]
  obtain ⟨s92,h92,p91,m91,r91⟩ := branch ha h91 (by decide) (j:=155) .CS 256
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (amount.toNat ≤ 32000000000)
    (by rw [flags90];simp only [ConditionHolds,subC,Bool.not_eq_true,decide_eq_true_eq,decide_eq_false_iff_not,Nat.not_le];rw [g6,addrVal (by decide : 32000000000 < 2^64),g1,addrVal (UInt64.toNat_lt _)])
  have b92 : s92.mem.read8 = s.mem.read8 := by rw [m91];exact b91
  exact ⟨_,
    h92,
    (p90.join p91),
    b92,
    (by rw [r91 0, r90 0, g0]),
    (by rw [r91 2, r90 2, g2]),
    (by rw [r91 4, r90 4, g4]),
    (by rw [r91 11, r90 11, g11]),
    (by rw [r91 9, r90 9, g9]),
    (by rw [r91 10, r90 10, g10]),
    (by rw [r91 12, r90 12, g12]),
    (by rw [r91 13, r90 13, g13]),
    (by rw [r91 5, r90 5, g5]),
    (by rw [r91 7, r90 7, g7]),
    (by rw [r91 1, r90 1, g1]),
    (by rw [r91 3, r90 3, g3]),
    (by rw [r91 6, r90 6, g6])⟩

end Lantern.Proofs.ARM64.GetPendingPartialWithdrawals
