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

def pkLog (e : Env) (a : Args) (j : Nat) : List Event := [
    ev e 38 (rd (cursor a j+32) 8),
    ev e 39,
    ev e 40]


theorem runPK (ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem.read8 ws next k) (small : ws.size ≤ limit a)
    {w : Withdrawal} (row : (prior m a)[j]? = some w)
    (h : Ready e 38 s)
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
    (g6 : get s 6 = addr (n+1)) :
    ∃ t, Ready e (if w.validatorIndex ≠ named idx then 45 else 41) t ∧
      Segment e s t (pkLog e a j) ∧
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
      get t 6 = addr (n+1) := by
  let s38 := s
  have h38 : Ready e 38 s38 := h
  have b38 : s38.mem.read8 = s.mem.read8 := rfl
  have hk := pub.done.1
  have read := frame pub small
  have ahead := priorRow row
  obtain ⟨s39,h39,p38,x38,r38,m38⟩ := readAt ha h38 (by decide) 8 3 32 (by decide) rfl
    (inRead ha h38 (priorAligned he ahead.1 (off:=32) (by decide) (by decide)).fit (priorAligned he ahead.1 (off:=32) (by decide) (by decide)).rd)
    (by rw [g3];exact (BitVec.ofNat_add (cursor a j) 32).symm) (w.validatorIndex.toNat) (by rw [b38];exact (read.read he (priorAligned he ahead.1 (off:=32) (by decide) (by decide)).toInput).trans ahead.2.1)
  have b39 : s39.mem.read8 = s.mem.read8 := by rw [m38]
  obtain ⟨s40,h40,p39,flags39,m39,r39⟩ := compareStep ha h39 (by decide) 8 7 rfl
  have b40 : s40.mem.read8 = s.mem.read8 := by rw [m39];exact b39
  obtain ⟨s41,h41,p40,m40,r40⟩ := branch ha h40 (by decide) (j:=45) .NE 20
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (w.validatorIndex ≠ named idx)
    (by rw [flags39,x38,r38 7 (by decide) (by decide),g7];simp only [ConditionHolds,subZ,different];exact tags _ _)
  have b41 : s41.mem.read8 = s.mem.read8 := by rw [m40];exact b40
  exact ⟨_,
    h41,
    ((p38.join p39).join p40),
    b41,
    (by rw [r40 0, r39 0, r38 0 (by decide) (by decide), g0]),
    (by rw [r40 2, r39 2, r38 2 (by decide) (by decide), g2]),
    (by rw [r40 4, r39 4, r38 4 (by decide) (by decide), g4]),
    (by rw [r40 11, r39 11, r38 11 (by decide) (by decide), g11]),
    (by rw [r40 9, r39 9, r38 9 (by decide) (by decide), g9]),
    (by rw [r40 10, r39 10, r38 10 (by decide) (by decide), g10]),
    (by rw [r40 12, r39 12, r38 12 (by decide) (by decide), g12]),
    (by rw [r40 13, r39 13, r38 13 (by decide) (by decide), g13]),
    (by rw [r40 5, r39 5, r38 5 (by decide) (by decide), g5]),
    (by rw [r40 7, r39 7, r38 7 (by decide) (by decide), g7]),
    (by rw [r40 1, r39 1, r38 1 (by decide) (by decide), g1]),
    (by rw [r40 3, r39 3, r38 3 (by decide) (by decide), g3]),
    (by rw [r40 6, r39 6, r38 6 (by decide) (by decide), g6])⟩

end Lantern.Proofs.ARM64.GetBuildersSweepWithdrawals
