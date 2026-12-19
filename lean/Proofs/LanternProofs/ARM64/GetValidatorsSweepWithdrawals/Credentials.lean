import LanternProofs.ValidatorSweepAmounts
import LanternProofs.GetValidatorsSweepWithdrawals
import LanternProofs.ARM64.GetValidatorsSweepWithdrawals.Sum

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


open Lantern.Reference.GetBuilderWithdrawals (Answer)
variable {path : Tape} {ans : Answer} {pos : Nat} {batch : Batch}

variable {res : Option UInt64} {xs : List Withdrawal}

variable {choice : Choice} {amount : UInt64}

theorem credentialsPath (ha : admitted e m a) (he : Entry m a)
    (safe : sum.toNat ≤ balance m a idx) (hi : idx < a.validators)
    (pub : Published m a s.mem.read8 ws next k) (small : ws.size ≤ limit a)
    (h : Ready e 64 s)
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
    (g1 : get s 1 = addr (sum.toNat)) :
    ∃ t, Ready e (if accepts m a idx then 81 else 157) t ∧
      Segment e s t (eventsLog e a (credentials m a idx)) ∧
      Published m a t.mem.read8 ws next k ∧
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
      get t 1 = addr ((net m a idx sum).toNat) ∧
      get t 3 = addr (source a idx) := by
  obtain ⟨s1,h1,p1,b1,v1_0,v1_2,v1_4,v1_11,v1_9,v1_10,v1_12,v1_13,v1_5,v1_7,v1_1,v1_8⟩ := runBalance ha he pub small hi h g0 g2 g4 g11 g9 g10 g12 g13 g5 g7 g1
  have pub1 : Published m a s1.mem.read8 ws next k := by rw [b1];exact pub
  rw [ite_eq_right (Nat.not_lt.mpr safe)] at h1
  obtain ⟨s2,h2,p2,b2,v2_0,v2_2,v2_4,v2_11,v2_9,v2_10,v2_12,v2_13,v2_5,v2_7,v2_1,v2_3,v2_8⟩ := runPrefixTest ha he pub1 small safe hi h1 v1_0 v1_2 v1_4 v1_11 v1_9 v1_10 v1_12 v1_13 v1_5 v1_7 v1_1 v1_8
  have pub2 : Published m a s2.mem.read8 ws next k := by rw [b2];exact pub1
  unfold credentials accepts
  by_cases flag : prefixByte m a idx = 1
  · rw [ite_eq_left flag] at h2
    simp only [flag, true_or, ite_true]
    exact ⟨s2,h2,p1.join (p2),pub2,v2_0,v2_2,v2_4,v2_11,v2_9,v2_10,v2_12,v2_13,v2_5,v2_7,v2_1,v2_3⟩
  · rw [ite_eq_right flag] at h2
    obtain ⟨s3,h3,p3,b3,v3_0,v3_2,v3_4,v3_11,v3_9,v3_10,v3_12,v3_13,v3_5,v3_7,v3_1,v3_3⟩ := runOther (amount:=net m a idx sum) ha he pub2 small h2 v2_0 v2_2 v2_4 v2_11 v2_9 v2_10 v2_12 v2_13 v2_5 v2_7 v2_1 v2_3 v2_8
    have pub3 : Published m a s3.mem.read8 ws next k := by rw [b3];exact pub2
    simp only [flag,false_or,ite_false]
    by_cases alt : prefixByte m a idx = lastPrefix a.era
    · rw [ite_eq_right (fun h => h alt)] at h3
      simp only [ite_eq_left alt]
      exact ⟨s3,h3,p1.join (p2.join (p3)),pub3,v3_0,v3_2,v3_4,v3_11,v3_9,v3_10,v3_12,v3_13,v3_5,v3_7,v3_1,v3_3⟩
    · rw [ite_eq_left alt] at h3
      simp only [ite_eq_right alt]
      exact ⟨s3,h3,p1.join (p2.join (p3)),pub3,v3_0,v3_2,v3_4,v3_11,v3_9,v3_10,v3_12,v3_13,v3_5,v3_7,v3_1,v3_3⟩

end Lantern.Proofs.ARM64.GetValidatorsSweepWithdrawals
