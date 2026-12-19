import LanternProofs.ValidatorSweepAmounts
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

def otherLog (e : Env) (_a : Args) : List Event := [
    ev e 79,
    ev e 80]


theorem runOther (ha : admitted e m a) (_he : Entry m a)
    (pub : Published m a s.mem.read8 ws next k) (small : ws.size ≤ limit a)
    {amount : UInt64}
    (h : Ready e 79 s)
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
    (g1 : get s 1 = addr (amount.toNat))
    (g3 : get s 3 = addr (source a idx))
    (g8 : get s 8 = addr (prefixByte m a idx)) :
    ∃ t, Ready e (if prefixByte m a idx ≠ lastPrefix a.era then 157 else 81) t ∧
      Segment e s t (otherLog e a) ∧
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
      get t 1 = addr (amount.toNat) ∧
      get t 3 = addr (source a idx) := by
  let s79 := s
  have h79 : Ready e 79 s79 := h
  have b79 : s79.mem.read8 = s.mem.read8 := rfl
  have hk := pub.done.1
  have read := frame pub small
  obtain ⟨s80,h80,p79,flags79,m79,r79⟩ := cmpConstant ha h79 (by decide) 8 (match a.mode with | .legacy => 1 | .modern => 2 | .gloas => 2 | .legacyMin => 1 | .modernMin => 2 | .gloasMin => 2) rfl
  have b80 : s80.mem.read8 = s.mem.read8 := by rw [m79]
  obtain ⟨s81,h81,p80,m80,r80⟩ := branch ha h80 (by decide) (j:=157) .NE 308
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (prefixByte m a idx ≠ lastPrefix a.era)
    (by rw [flags79,g8];simp only [ConditionHolds,subZ];have h := notEq (prefixLt m a idx) (lastLt a);unfold Args.mode;generalize a.era = k at *;cases a.preset <;> cases k <;> exact h)
  have b81 : s81.mem.read8 = s.mem.read8 := by rw [m80];exact b80
  exact ⟨_,
    h81,
    (p79.join p80),
    b81,
    (by rw [r80 0, r79 0, g0]),
    (by rw [r80 2, r79 2, g2]),
    (by rw [r80 4, r79 4, g4]),
    (by rw [r80 11, r79 11, g11]),
    (by rw [r80 9, r79 9, g9]),
    (by rw [r80 10, r79 10, g10]),
    (by rw [r80 12, r79 12, g12]),
    (by rw [r80 13, r79 13, g13]),
    (by rw [r80 5, r79 5, g5]),
    (by rw [r80 7, r79 7, g7]),
    (by rw [r80 1, r79 1, g1]),
    (by rw [r80 3, r79 3, g3])⟩

end Lantern.Proofs.ARM64.GetValidatorsSweepWithdrawals
