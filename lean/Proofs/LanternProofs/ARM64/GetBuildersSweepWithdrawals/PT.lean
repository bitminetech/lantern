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

def ptLog (e : Env) (_a : Args) : List Event := [
    ev e 37]


theorem runPT (ha : admitted e m a) (_he : Entry m a)
    (pub : Published m a s.mem.read8 ws next k) (small : ws.size ≤ limit a)
    (hn : n < 2^64)
    (h : Ready e 37 s)
    (g0 : get s 0 = addr (a.state))
    (g2 : get s 2 = addr (a.prior))
    (g4 : get s 4 = addr (a.out))
    (g11 : get s 11 = addr (a.used))
    (g9 : get s 9 = addr (field a))
    (g10 : get s 10 = addr (a.builders))
    (g12 : get s 12 = addr (maximum a))
    (g13 : get s 13 = addr (epoch a))
    (g5 : get s 5 = addr (idx))
    (g7 : get s 7 = addr ((named idx).toNat))
    (g1 : get s 1 = addr (sum.toNat))
    (g3 : get s 3 = addr (cursor a j))
    (g6 : get s 6 = addr (n)) :
    ∃ t, Ready e (if n = 0 then 48 else 38) t ∧
      Segment e s t (ptLog e a) ∧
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
      get t 7 = addr ((named idx).toNat) ∧
      get t 1 = addr (sum.toNat) ∧
      get t 3 = addr (cursor a j) ∧
      get t 6 = addr (n) := by
  let s37 := s
  have h37 : Ready e 37 s37 := h
  have b37 : s37.mem.read8 = s.mem.read8 := rfl
  have hk := pub.done.1
  have read := frame pub small
  obtain ⟨s38,h38,p37,m37,r37⟩ := cbz ha h37 (by decide) (j:=48) 6 44
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (n = 0)
    (by rw [g6];exact addrZero hn)
  have b38 : s38.mem.read8 = s.mem.read8 := by rw [m37]
  exact ⟨_,
    h38,
    p37,
    b38,
    (by rw [r37 0, g0]),
    (by rw [r37 2, g2]),
    (by rw [r37 4, g4]),
    (by rw [r37 11, g11]),
    (by rw [r37 9, g9]),
    (by rw [r37 10, g10]),
    (by rw [r37 12, g12]),
    (by rw [r37 13, g13]),
    (by rw [r37 5, g5]),
    (by rw [r37 7, g7]),
    (by rw [r37 1, g1]),
    (by rw [r37 3, g3]),
    (by rw [r37 6, g6])⟩

end Lantern.Proofs.ARM64.GetBuildersSweepWithdrawals
