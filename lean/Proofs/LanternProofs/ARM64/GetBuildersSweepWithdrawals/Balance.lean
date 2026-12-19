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

def balanceLog (e : Env) (a : Args) (idx : Nat) : List Event := [
    ev e 70 (rd (source a idx+72) 8),
    ev e 71,
    ev e 72]


theorem runBalance (ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem.read8 ws next k) (small : ws.size ≤ limit a)
    (hi : idx < a.builders)
    (h : Ready e 70 s)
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
    (g3 : get s 3 = addr (source a idx)) :
    ∃ t, Ready e (if balance m a idx ≤ sum.toNat then 132 else 73) t ∧
      Segment e s t (balanceLog e a idx) ∧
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
      get t 3 = addr (source a idx) ∧
      get t 8 = addr (balance m a idx) := by
  let s70 := s
  have h70 : Ready e 70 s70 := h
  have b70 : s70.mem.read8 = s.mem.read8 := rfl
  have hk := pub.done.1
  have read := frame pub small
  obtain ⟨s71,h71,p70,x70,r70,m70⟩ := readAt ha h70 (by decide) 8 3 72 (by decide) rfl
    (inRead ha h70 (itemAligned he hi (off:=72) (by decide) (by decide)).fit (itemAligned he hi (off:=72) (by decide) (by decide)).rd)
    (by rw [g3];exact (BitVec.ofNat_add (source a idx) 72).symm) (balance m a idx) (by rw [b70];exact (read.read he (itemAligned he hi (off:=72) (by decide) (by decide)).toInput).trans rfl)
  have b71 : s71.mem.read8 = s.mem.read8 := by rw [m70]
  obtain ⟨s72,h72,p71,flags71,m71,r71⟩ := compareStep ha h71 (by decide) 1 8 rfl
  have b72 : s72.mem.read8 = s.mem.read8 := by rw [m71];exact b71
  obtain ⟨s73,h73,p72,m72,r72⟩ := branch ha h72 (by decide) (j:=132) .CS 240
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (balance m a idx ≤ sum.toNat)
    (by rw [flags71];simp only [ConditionHolds,subC,Bool.not_eq_true,decide_eq_true_eq,decide_eq_false_iff_not,Nat.not_le];rw [r70 1 (by decide) (by decide),g1,addrVal (UInt64.toNat_lt _),x70,addrVal (show balance m a idx < 2^64 from GetIndexForNewBuilder.u64At_lt _ _)])
  have b73 : s73.mem.read8 = s.mem.read8 := by rw [m72];exact b72
  exact ⟨_,
    h73,
    ((p70.join p71).join p72),
    b73,
    (by rw [r72 0, r71 0, r70 0 (by decide) (by decide), g0]),
    (by rw [r72 2, r71 2, r70 2 (by decide) (by decide), g2]),
    (by rw [r72 4, r71 4, r70 4 (by decide) (by decide), g4]),
    (by rw [r72 11, r71 11, r70 11 (by decide) (by decide), g11]),
    (by rw [r72 9, r71 9, r70 9 (by decide) (by decide), g9]),
    (by rw [r72 10, r71 10, r70 10 (by decide) (by decide), g10]),
    (by rw [r72 12, r71 12, r70 12 (by decide) (by decide), g12]),
    (by rw [r72 13, r71 13, r70 13 (by decide) (by decide), g13]),
    (by rw [r72 5, r71 5, r70 5 (by decide) (by decide), g5]),
    (by rw [r72 7, r71 7, r70 7 (by decide) (by decide), g7]),
    (by rw [r72 1, r71 1, r70 1 (by decide) (by decide), g1]),
    (by rw [r72 3, r71 3, r70 3 (by decide) (by decide), g3]),
    (by rw [r72 8, r71 8, x70])⟩

end Lantern.Proofs.ARM64.GetBuildersSweepWithdrawals
