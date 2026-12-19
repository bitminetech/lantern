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

def wkLog (e : Env) (a : Args) (j : Nat) : List Event := [
    ev e 51 (rd (dest a j+48) 8),
    ev e 52,
    ev e 53]


theorem runWK (ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem.read8 ws next k) (small : ws.size ≤ limit a)
    {w : Withdrawal} (row : ws[j]? = some w)
    (h : Ready e 51 s)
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
    (g3 : get s 3 = addr (dest a j))
    (g6 : get s 6 = addr (n+1)) :
    ∃ t, Ready e (if w.validatorIndex ≠ named idx then 58 else 54) t ∧
      Segment e s t (wkLog e a j) ∧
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
      get t 3 = addr (dest a j) ∧
      get t 6 = addr (n+1) := by
  let s51 := s
  have h51 : Ready e 51 s51 := h
  have b51 : s51.mem.read8 = s.mem.read8 := rfl
  have hk := pub.done.1
  have read := frame pub small
  have ahead := publishedRow pub row
  obtain ⟨s52,h52,p51,x51,r51,m51⟩ := readAt ha h51 (by decide) 8 3 48 (by decide) rfl
    (readOut ha h51 (destSpan he (i:=j) (Nat.lt_of_lt_of_le ahead.1 small) (n:=8) (off:=48) (by decide) (by decide)))
    (by rw [g3];exact (BitVec.ofNat_add (dest a j) 48).symm) (w.validatorIndex.toNat) (by rw [b51];exact ahead.2.1)
  have b52 : s52.mem.read8 = s.mem.read8 := by rw [m51]
  obtain ⟨s53,h53,p52,flags52,m52,r52⟩ := compareStep ha h52 (by decide) 8 7 rfl
  have b53 : s53.mem.read8 = s.mem.read8 := by rw [m52];exact b52
  obtain ⟨s54,h54,p53,m53,r53⟩ := branch ha h53 (by decide) (j:=58) .NE 20
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (w.validatorIndex ≠ named idx)
    (by rw [flags52,x51,r51 7 (by decide) (by decide),g7];simp only [ConditionHolds,subZ,different];exact tags _ _)
  have b54 : s54.mem.read8 = s.mem.read8 := by rw [m53];exact b53
  exact ⟨_,
    h54,
    ((p51.join p52).join p53),
    b54,
    (by rw [r53 0, r52 0, r51 0 (by decide) (by decide), g0]),
    (by rw [r53 2, r52 2, r51 2 (by decide) (by decide), g2]),
    (by rw [r53 4, r52 4, r51 4 (by decide) (by decide), g4]),
    (by rw [r53 11, r52 11, r51 11 (by decide) (by decide), g11]),
    (by rw [r53 9, r52 9, r51 9 (by decide) (by decide), g9]),
    (by rw [r53 10, r52 10, r51 10 (by decide) (by decide), g10]),
    (by rw [r53 12, r52 12, r51 12 (by decide) (by decide), g12]),
    (by rw [r53 13, r52 13, r51 13 (by decide) (by decide), g13]),
    (by rw [r53 5, r52 5, r51 5 (by decide) (by decide), g5]),
    (by rw [r53 7, r52 7, r51 7 (by decide) (by decide), g7]),
    (by rw [r53 1, r52 1, r51 1 (by decide) (by decide), g1]),
    (by rw [r53 3, r52 3, r51 3 (by decide) (by decide), g3]),
    (by rw [r53 6, r52 6, r51 6 (by decide) (by decide), g6])⟩

end Lantern.Proofs.ARM64.GetBuildersSweepWithdrawals
