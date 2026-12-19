import LanternProofs.ValidatorSweepAmounts
import LanternProofs.GetValidatorsSweepWithdrawals
import LanternProofs.ARM64.GetValidatorsSweepWithdrawals.Loop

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

theorem route (ha : admitted e m a) (he : Entry m a) {last : EndAt} (sched : Schedule m a last path)
    (h : Ready e 0 s) (orig : s.mem.read8 = m)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (a.number))
    (g2 : get s 2 = addr (a.prior))
    (g3 : get s 3 = addr (a.scratch))
    (g4 : get s 4 = addr (a.out)) :
    ∃ t, Ready e (returnAt last) t ∧
      Segment e s t (eventsLog e a (path)) ∧
      Lantern.Proofs.GetValidatorsSweepWithdrawals.Frame m a t.mem.read8 ∧
      Result m a (get t 0).toNat t.mem.read8 := by
  obtain ⟨s1,h1,p1,b1,v1_0,v1_1,v1_2,v1_4⟩ := runScratch ha he h orig g0 g1 g2 g3 g4
  cases sched with
  | short low =>
    rw [ite_eq_left low] at h1
    obtain ⟨s9,h9,p9,b9,v9_0⟩ := runShort ha h1
    have same := b9.trans b1
    refine ⟨s9,h9,p1.join (p9),fun q _ => congrFun same q,⟨?_,fun _ hs => Lantern.Reference.GetValidatorsSweepWithdrawals.agreement he hs⟩⟩
    rw [v9_0,ite_eq_right (Nat.not_le.mpr low)]
    exact ⟨rfl,same⟩
  | invalid enough bad =>
    rw [ite_eq_right (Nat.not_lt.mpr enough)] at h1
    obtain ⟨s2,h2,p2,b2,v2_0,v2_1,v2_2,v2_4,v2_11⟩ := runLimit ha he h1 b1 v1_0 v1_1 v1_2 v1_4
    have pos : 0 < limit a := by unfold limit maxCount;cases a.preset <;> decide
    rw [ite_eq_left (show limit a-1 < a.used by omega)] at h2
    obtain ⟨s9,h9,p9,b9,v9_0⟩ := runInvalid ha h2
    have same := b9.trans b2
    refine ⟨s9,h9,p1.join (p2.join (p9)),fun q _ => congrFun same q,⟨?_,fun _ hs => Lantern.Reference.GetValidatorsSweepWithdrawals.agreement he hs⟩⟩
    rw [v9_0,ite_eq_left enough,expected,ite_eq_right (Nat.not_lt.mpr bad)]
    exact ⟨rfl,same⟩
  | run enough valid main =>
    rw [ite_eq_right (Nat.not_lt.mpr enough)] at h1
    obtain ⟨s2,h2,p2,b2,v2_0,v2_1,v2_2,v2_4,v2_11⟩ := runLimit ha he h1 b1 v1_0 v1_1 v1_2 v1_4
    rw [ite_eq_right (show ¬limit a-1 < a.used by omega)] at h2
    obtain ⟨s3,h3,p3,b3,v3_0,v3_2,v3_4,v3_11⟩ := runInit ha he h2 b2 v2_0 v2_1 v2_2 v2_4 v2_11
    have small : (#[] : Array Withdrawal).size ≤ limit a := by simp
    obtain ⟨s4,h4,p4,b4,v4_0,v4_2,v4_4,v4_11,v4_9,v4_10,v4_12,v4_13,v4_5⟩ := runPrep ha he b3 small h3 v3_0 v3_2 v3_4 v3_11
    have pub4 : Published m a s4.mem.read8 #[] (UInt64.ofNat a.first) 0 := by rw [b4];exact b3
    obtain ⟨s5,h5,p5,b5,proof⟩ := traverse ha he (Nat.le_of_lt valid) main (Nat.zero_add _) he.startLt pub4 small h4 v4_0 v4_2 v4_4 v4_11 v4_9 v4_10 v4_12 v4_13 v4_5
    refine ⟨s5,h5,p1.join (p2.join (p3.join (p4.join (p5)))),b5,⟨?_,fun _ hs => Lantern.Reference.GetValidatorsSweepWithdrawals.agreement he hs⟩⟩
    rw [ite_eq_left enough,expected,ite_eq_left valid]
    apply postNormal
    rw [main.value]
    exact proof

end Lantern.Proofs.ARM64.GetValidatorsSweepWithdrawals
