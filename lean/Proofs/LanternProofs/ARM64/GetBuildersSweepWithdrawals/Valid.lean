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

def validLog (e : Env) (_a : Args) : List Event := [
    ev e 31,
    ev e 32]


theorem runValid (ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem.read8 ws next k) (small : ws.size ≤ limit a)
    (hi : idx < 2^64)
    (h : Ready e 31 s)
    (g0 : get s 0 = addr (a.state))
    (g2 : get s 2 = addr (a.prior))
    (g4 : get s 4 = addr (a.out))
    (g11 : get s 11 = addr (a.used))
    (g9 : get s 9 = addr (field a))
    (g10 : get s 10 = addr (a.builders))
    (g12 : get s 12 = addr (maximum a))
    (g13 : get s 13 = addr (epoch a))
    (g5 : get s 5 = addr (idx)) :
    ∃ t, Ready e (if a.builders ≤ idx then 146 else 33) t ∧
      Segment e s t (validLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 2 = addr (a.prior) ∧
      get t 4 = addr (a.out) ∧
      get t 11 = addr (a.used) ∧
      get t 9 = addr (field a) ∧
      get t 10 = addr (a.builders) ∧
      get t 12 = addr (maximum a) ∧
      get t 13 = addr (epoch a) ∧
      get t 5 = addr (idx) := by
  let s31 := s
  have h31 : Ready e 31 s31 := h
  have b31 : s31.mem.read8 = s.mem.read8 := rfl
  have hk := pub.done.1
  have read := frame pub small
  obtain ⟨s32,h32,p31,flags31,m31,r31⟩ := compareStep ha h31 (by decide) 5 10 rfl
  have b32 : s32.mem.read8 = s.mem.read8 := by rw [m31]
  obtain ⟨s33,h33,p32,m32,r32⟩ := branch ha h32 (by decide) (j:=146) .CS 456
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (a.builders ≤ idx)
    (by rw [flags31];simp only [ConditionHolds,subC,Bool.not_eq_true,decide_eq_true_eq,decide_eq_false_iff_not,Nat.not_le];rw [g5,addrVal hi,g10,addrVal he.buildersLt])
  have b33 : s33.mem.read8 = s.mem.read8 := by rw [m32];exact b32
  exact ⟨_,
    h33,
    (p31.join p32),
    b33,
    (by rw [r32 0, r31 0, g0]),
    (by rw [r32 2, r31 2, g2]),
    (by rw [r32 4, r31 4, g4]),
    (by rw [r32 11, r31 11, g11]),
    (by rw [r32 9, r31 9, g9]),
    (by rw [r32 10, r31 10, g10]),
    (by rw [r32 12, r31 12, g12]),
    (by rw [r32 13, r31 13, g13]),
    (by rw [r32 5, r31 5, g5])⟩

end Lantern.Proofs.ARM64.GetBuildersSweepWithdrawals
