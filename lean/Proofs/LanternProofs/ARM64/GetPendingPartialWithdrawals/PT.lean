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

def ptLog (e : Env) (_a : Args) : List Event := [
    ev e 44]


theorem runPT (ha : admitted e m a) (_he : Entry m a)
    (pub : Published m a s.mem.read8 ws next k) (small : ws.size ≤ limit a)
    (hn : n < 2^64)
    (h : Ready e 44 s)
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
    (g6 : get s 6 = addr (n)) :
    ∃ t, Ready e (if n = 0 then 55 else 45) t ∧
      Segment e s t (ptLog e a) ∧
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
      get t 3 = addr (cursor a j) ∧
      get t 6 = addr (n) := by
  let s44 := s
  have h44 : Ready e 44 s44 := h
  have b44 : s44.mem.read8 = s.mem.read8 := rfl
  have hk := pub.done.1
  have read := frame pub small
  obtain ⟨s45,h45,p44,m44,r44⟩ := cbz ha h44 (by decide) (j:=55) 6 44
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (n = 0)
    (by rw [g6];exact addrZero hn)
  have b45 : s45.mem.read8 = s.mem.read8 := by rw [m44]
  exact ⟨_,
    h45,
    p44,
    b45,
    (by rw [r44 0, g0]),
    (by rw [r44 2, g2]),
    (by rw [r44 4, g4]),
    (by rw [r44 11, g11]),
    (by rw [r44 9, g9]),
    (by rw [r44 10, g10]),
    (by rw [r44 12, g12]),
    (by rw [r44 13, g13]),
    (by rw [r44 5, g5]),
    (by rw [r44 7, g7]),
    (by rw [r44 1, g1]),
    (by rw [r44 3, g3]),
    (by rw [r44 6, g6])⟩

end Lantern.Proofs.ARM64.GetPendingPartialWithdrawals
