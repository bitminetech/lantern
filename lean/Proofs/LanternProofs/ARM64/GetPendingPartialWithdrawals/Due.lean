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

def dueLog (e : Env) (a : Args) (k : Nat) : List Event := [
    ev e 35 (rd (pending a k+16) 8),
    ev e 36,
    ev e 37]


theorem runDue (ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem.read8 ws next k) (small : ws.size ≤ limit a)
    (hq : k < a.queued)
    (h : Ready e 35 s)
    (g0 : get s 0 = addr (a.state))
    (g2 : get s 2 = addr (a.prior))
    (g4 : get s 4 = addr (a.out))
    (g11 : get s 11 = addr (a.used))
    (g9 : get s 9 = addr (field a))
    (g10 : get s 10 = addr (a.validators))
    (g12 : get s 12 = addr (a.queued))
    (g13 : get s 13 = addr (epoch a))
    (g5 : get s 5 = addr (pending a k)) :
    ∃ t, Ready e (if epoch a < readyAt m a k then 160 else 38) t ∧
      Segment e s t (dueLog e a k) ∧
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
  let s35 := s
  have h35 : Ready e 35 s35 := h
  have b35 : s35.mem.read8 = s.mem.read8 := rfl
  have hk := pub.done.1
  have read := frame pub small
  obtain ⟨s36,h36,p35,x35,r35,m35⟩ := readAt ha h35 (by decide) 8 5 16 (by decide) rfl
    (inRead ha h35 (pendingSpan he hq (off:=16) (by decide) (by decide)).fit (pendingSpan he hq (off:=16) (by decide) (by decide)).rd)
    (by rw [g5];exact (BitVec.ofNat_add (pending a k) 16).symm) (readyAt m a k) (by rw [b35];exact (read.read he (pendingSpan he hq (off:=16) (by decide) (by decide)).toInput).trans rfl)
  have b36 : s36.mem.read8 = s.mem.read8 := by rw [m35]
  obtain ⟨s37,h37,p36,flags36,m36,r36⟩ := compareStep ha h36 (by decide) 13 8 rfl
  have b37 : s37.mem.read8 = s.mem.read8 := by rw [m36];exact b36
  obtain ⟨s38,h38,p37,m37,r37⟩ := branch ha h37 (by decide) (j:=160) .CC 492
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (epoch a < readyAt m a k)
    (by rw [flags36,subZero,r35 13 (by decide) (by decide),g13,addrVal (clockLt he),x35,addrVal (show readyAt m a k < 2^64 from GetIndexForNewBuilder.u64At_lt _ _)])
  have b38 : s38.mem.read8 = s.mem.read8 := by rw [m37];exact b37
  exact ⟨_,
    h38,
    ((p35.join p36).join p37),
    b38,
    (by rw [r37 0, r36 0, r35 0 (by decide) (by decide), g0]),
    (by rw [r37 2, r36 2, r35 2 (by decide) (by decide), g2]),
    (by rw [r37 4, r36 4, r35 4 (by decide) (by decide), g4]),
    (by rw [r37 11, r36 11, r35 11 (by decide) (by decide), g11]),
    (by rw [r37 9, r36 9, r35 9 (by decide) (by decide), g9]),
    (by rw [r37 10, r36 10, r35 10 (by decide) (by decide), g10]),
    (by rw [r37 12, r36 12, r35 12 (by decide) (by decide), g12]),
    (by rw [r37 13, r36 13, r35 13 (by decide) (by decide), g13]),
    (by rw [r37 5, r36 5, r35 5 (by decide) (by decide), g5])⟩

end Lantern.Proofs.ARM64.GetPendingPartialWithdrawals
