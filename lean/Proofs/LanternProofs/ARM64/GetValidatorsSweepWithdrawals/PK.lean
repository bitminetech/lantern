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

def pkLog (e : Env) (a : Args) (j : Nat) : List Event := [
    ev e 41 (rd (cursor a j+32) 8),
    ev e 42,
    ev e 43]


theorem runPK (ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem.read8 ws next k) (small : ws.size ≤ limit a)
    {w : Withdrawal} (row : (prior m a)[j]? = some w)
    (h : Ready e 41 s)
    (g0 : get s 0 = addr (a.state))
    (g2 : get s 2 = addr (a.prior))
    (g4 : get s 4 = addr (a.out))
    (g11 : get s 11 = addr (a.used))
    (g9 : get s 9 = addr (field a))
    (g10 : get s 10 = addr (a.validators))
    (g12 : get s 12 = addr (maximum a))
    (g13 : get s 13 = addr (epoch a))
    (g5 : get s 5 = addr (idx))
    (g7 : get s 7 = addr ((named idx).toNat))
    (g1 : get s 1 = addr (sum.toNat))
    (g3 : get s 3 = addr (cursor a j))
    (g6 : get s 6 = addr (n+1)) :
    ∃ t, Ready e (if w.validatorIndex ≠ named idx then 48 else 44) t ∧
      Segment e s t (pkLog e a j) ∧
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
      get t 7 = addr ((named idx).toNat) ∧
      get t 1 = addr (sum.toNat) ∧
      get t 3 = addr (cursor a j) ∧
      get t 6 = addr (n+1) := by
  let s41 := s
  have h41 : Ready e 41 s41 := h
  have b41 : s41.mem.read8 = s.mem.read8 := rfl
  have hk := pub.done.1
  have read := frame pub small
  have ahead := priorRow row
  obtain ⟨s42,h42,p41,x41,r41,m41⟩ := readAt ha h41 (by decide) 8 3 32 (by decide) rfl
    (inRead ha h41 (priorAligned he ahead.1 (off:=32) (by decide) (by decide)).fit (priorAligned he ahead.1 (off:=32) (by decide) (by decide)).rd)
    (by rw [g3];exact (BitVec.ofNat_add (cursor a j) 32).symm) (w.validatorIndex.toNat) (by rw [b41];exact (read.read he (priorAligned he ahead.1 (off:=32) (by decide) (by decide)).toInput).trans ahead.2.1)
  have b42 : s42.mem.read8 = s.mem.read8 := by rw [m41]
  obtain ⟨s43,h43,p42,flags42,m42,r42⟩ := compareStep ha h42 (by decide) 8 7 rfl
  have b43 : s43.mem.read8 = s.mem.read8 := by rw [m42];exact b42
  obtain ⟨s44,h44,p43,m43,r43⟩ := branch ha h43 (by decide) (j:=48) .NE 20
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (w.validatorIndex ≠ named idx)
    (by rw [flags42,x41,r41 7 (by decide) (by decide),g7];simp only [ConditionHolds,subZ,different];exact tags _ _)
  have b44 : s44.mem.read8 = s.mem.read8 := by rw [m43];exact b43
  exact ⟨_,
    h44,
    ((p41.join p42).join p43),
    b44,
    (by rw [r43 0, r42 0, r41 0 (by decide) (by decide), g0]),
    (by rw [r43 2, r42 2, r41 2 (by decide) (by decide), g2]),
    (by rw [r43 4, r42 4, r41 4 (by decide) (by decide), g4]),
    (by rw [r43 11, r42 11, r41 11 (by decide) (by decide), g11]),
    (by rw [r43 9, r42 9, r41 9 (by decide) (by decide), g9]),
    (by rw [r43 10, r42 10, r41 10 (by decide) (by decide), g10]),
    (by rw [r43 12, r42 12, r41 12 (by decide) (by decide), g12]),
    (by rw [r43 13, r42 13, r41 13 (by decide) (by decide), g13]),
    (by rw [r43 5, r42 5, r41 5 (by decide) (by decide), g5]),
    (by rw [r43 7, r42 7, r41 7 (by decide) (by decide), g7]),
    (by rw [r43 1, r42 1, r41 1 (by decide) (by decide), g1]),
    (by rw [r43 3, r42 3, r41 3 (by decide) (by decide), g3]),
    (by rw [r43 6, r42 6, r41 6 (by decide) (by decide), g6])⟩

end Lantern.Proofs.ARM64.GetValidatorsSweepWithdrawals
