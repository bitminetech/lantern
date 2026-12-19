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

def wkLog (e : Env) (a : Args) (j : Nat) : List Event := [
    ev e 58 (rd (dest a j+48) 8),
    ev e 59,
    ev e 60]


theorem runWK (ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem.read8 ws next k) (small : ws.size ≤ limit a)
    {w : Withdrawal} (row : ws[j]? = some w)
    (h : Ready e 58 s)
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
    (g3 : get s 3 = addr (dest a j))
    (g6 : get s 6 = addr (n+1)) :
    ∃ t, Ready e (if w.validatorIndex ≠ named idx then 65 else 61) t ∧
      Segment e s t (wkLog e a j) ∧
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
      get t 1 = addr (sum.toNat) ∧
      get t 3 = addr (dest a j) ∧
      get t 6 = addr (n+1) := by
  let s58 := s
  have h58 : Ready e 58 s58 := h
  have b58 : s58.mem.read8 = s.mem.read8 := rfl
  have hk := pub.done.1
  have read := frame pub small
  have ahead := publishedRow pub row
  obtain ⟨s59,h59,p58,x58,r58,m58⟩ := readAt ha h58 (by decide) 8 3 48 (by decide) rfl
    (readOut ha h58 (destSpan he (i:=j) (Nat.lt_of_lt_of_le ahead.1 small) (n:=8) (off:=48) (by decide) (by decide)))
    (by rw [g3];exact (BitVec.ofNat_add (dest a j) 48).symm) (w.validatorIndex.toNat) (by rw [b58];exact ahead.2.1)
  have b59 : s59.mem.read8 = s.mem.read8 := by rw [m58]
  obtain ⟨s60,h60,p59,flags59,m59,r59⟩ := compareStep ha h59 (by decide) 8 7 rfl
  have b60 : s60.mem.read8 = s.mem.read8 := by rw [m59];exact b59
  obtain ⟨s61,h61,p60,m60,r60⟩ := branch ha h60 (by decide) (j:=65) .NE 20
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (w.validatorIndex ≠ named idx)
    (by rw [flags59,x58,r58 7 (by decide) (by decide),g7];simp only [ConditionHolds,subZ,different];exact tagIndex _ _)
  have b61 : s61.mem.read8 = s.mem.read8 := by rw [m60];exact b60
  exact ⟨_,
    h61,
    ((p58.join p59).join p60),
    b61,
    (by rw [r60 0, r59 0, r58 0 (by decide) (by decide), g0]),
    (by rw [r60 2, r59 2, r58 2 (by decide) (by decide), g2]),
    (by rw [r60 4, r59 4, r58 4 (by decide) (by decide), g4]),
    (by rw [r60 11, r59 11, r58 11 (by decide) (by decide), g11]),
    (by rw [r60 9, r59 9, r58 9 (by decide) (by decide), g9]),
    (by rw [r60 10, r59 10, r58 10 (by decide) (by decide), g10]),
    (by rw [r60 12, r59 12, r58 12 (by decide) (by decide), g12]),
    (by rw [r60 13, r59 13, r58 13 (by decide) (by decide), g13]),
    (by rw [r60 5, r59 5, r58 5 (by decide) (by decide), g5]),
    (by rw [r60 7, r59 7, r58 7 (by decide) (by decide), g7]),
    (by rw [r60 1, r59 1, r58 1 (by decide) (by decide), g1]),
    (by rw [r60 3, r59 3, r58 3 (by decide) (by decide), g3]),
    (by rw [r60 6, r59 6, r58 6 (by decide) (by decide), g6])⟩

end Lantern.Proofs.ARM64.GetPendingPartialWithdrawals
