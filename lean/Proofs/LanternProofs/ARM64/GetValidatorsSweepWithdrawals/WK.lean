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

def wkLog (e : Env) (a : Args) (j : Nat) : List Event := [
    ev e 54 (rd (dest a j+48) 8),
    ev e 55,
    ev e 56]


theorem runWK (ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem.read8 ws next k) (small : ws.size ≤ limit a)
    {w : Withdrawal} (row : ws[j]? = some w)
    (h : Ready e 54 s)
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
    (g3 : get s 3 = addr (dest a j))
    (g6 : get s 6 = addr (n+1)) :
    ∃ t, Ready e (if w.validatorIndex ≠ named idx then 61 else 57) t ∧
      Segment e s t (wkLog e a j) ∧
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
      get t 3 = addr (dest a j) ∧
      get t 6 = addr (n+1) := by
  let s54 := s
  have h54 : Ready e 54 s54 := h
  have b54 : s54.mem.read8 = s.mem.read8 := rfl
  have hk := pub.done.1
  have read := frame pub small
  have ahead := publishedRow pub row
  obtain ⟨s55,h55,p54,x54,r54,m54⟩ := readAt ha h54 (by decide) 8 3 48 (by decide) rfl
    (readOut ha h54 (destSpan he (i:=j) (Nat.lt_of_lt_of_le ahead.1 small) (n:=8) (off:=48) (by decide) (by decide)))
    (by rw [g3];exact (BitVec.ofNat_add (dest a j) 48).symm) (w.validatorIndex.toNat) (by rw [b54];exact ahead.2.1)
  have b55 : s55.mem.read8 = s.mem.read8 := by rw [m54]
  obtain ⟨s56,h56,p55,flags55,m55,r55⟩ := compareStep ha h55 (by decide) 8 7 rfl
  have b56 : s56.mem.read8 = s.mem.read8 := by rw [m55];exact b55
  obtain ⟨s57,h57,p56,m56,r56⟩ := branch ha h56 (by decide) (j:=61) .NE 20
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (w.validatorIndex ≠ named idx)
    (by rw [flags55,x54,r54 7 (by decide) (by decide),g7];simp only [ConditionHolds,subZ,different];exact tags _ _)
  have b57 : s57.mem.read8 = s.mem.read8 := by rw [m56];exact b56
  exact ⟨_,
    h57,
    ((p54.join p55).join p56),
    b57,
    (by rw [r56 0, r55 0, r54 0 (by decide) (by decide), g0]),
    (by rw [r56 2, r55 2, r54 2 (by decide) (by decide), g2]),
    (by rw [r56 4, r55 4, r54 4 (by decide) (by decide), g4]),
    (by rw [r56 11, r55 11, r54 11 (by decide) (by decide), g11]),
    (by rw [r56 9, r55 9, r54 9 (by decide) (by decide), g9]),
    (by rw [r56 10, r55 10, r54 10 (by decide) (by decide), g10]),
    (by rw [r56 12, r55 12, r54 12 (by decide) (by decide), g12]),
    (by rw [r56 13, r55 13, r54 13 (by decide) (by decide), g13]),
    (by rw [r56 5, r55 5, r54 5 (by decide) (by decide), g5]),
    (by rw [r56 7, r55 7, r54 7 (by decide) (by decide), g7]),
    (by rw [r56 1, r55 1, r54 1 (by decide) (by decide), g1]),
    (by rw [r56 3, r55 3, r54 3 (by decide) (by decide), g3]),
    (by rw [r56 6, r55 6, r54 6 (by decide) (by decide), g6])⟩

end Lantern.Proofs.ARM64.GetValidatorsSweepWithdrawals
