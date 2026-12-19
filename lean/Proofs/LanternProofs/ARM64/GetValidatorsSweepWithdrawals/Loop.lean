import LanternProofs.ValidatorSweepAmounts
import LanternProofs.GetValidatorsSweepWithdrawals
import LanternProofs.ARM64.GetValidatorsSweepWithdrawals.Advance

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

theorem traverse (ha : admitted e m a) (he : Entry m a)
    (valid : a.used ≤ limit a) (sweep : Sweep m a n ws next idx k ans path)
    (fuel : k+n = visits a) (hi0 : idx < 2^64)
    (pub : Published m a s.mem.read8 ws next k) (small : ws.size ≤ limit a)
    (h : Ready e 25 s)
    (g0 : get s 0 = addr (a.state))
    (g2 : get s 2 = addr (a.prior))
    (g4 : get s 4 = addr (a.out))
    (g11 : get s 11 = addr (a.used))
    (g9 : get s 9 = addr (field a))
    (g10 : get s 10 = addr (a.validators))
    (g12 : get s 12 = addr (maximum a))
    (g13 : get s 13 = addr (epoch a))
    (g5 : get s 5 = addr (idx)) :
    ∃ t, Ready e (returnAt (terminal ans)) t ∧
      Segment e s t (eventsLog e a (path)) ∧
      Lantern.Proofs.GetValidatorsSweepWithdrawals.Frame m a t.mem.read8 ∧
      Post m a (get t 0).toNat t.mem.read8 ans := by
  induction sweep generalizing s with
  | @endMax ws next idx k end0 =>
    change k+0 = min a.validators (maximum a) at fuel
    obtain ⟨s1,h1,p1,b1,v1_0,v1_2,v1_4,v1_11,v1_9,v1_10,v1_12,v1_13,v1_5,v1_8⟩ := runBound ha he pub small h g0 g2 g4 g11 g9 g10 g12 g13 g5
    have pub1 : Published m a s1.mem.read8 ws next k := by rw [b1];exact pub
    rw [ite_eq_left end0] at h1
    obtain ⟨s9,h9,p9,b9,v9_0⟩ := runDone ha h1
    exact ⟨s9,h9,p1.join (p9),by rw [b9];exact frame pub1 small,by rw [v9_0,b9];exact ⟨rfl,pub1⟩⟩
  | @endCount ws next idx k lt end0 =>
    change k+0 = min a.validators (maximum a) at fuel
    obtain ⟨s1,h1,p1,b1,v1_0,v1_2,v1_4,v1_11,v1_9,v1_10,v1_12,v1_13,v1_5,v1_8⟩ := runBound ha he pub small h g0 g2 g4 g11 g9 g10 g12 g13 g5
    have pub1 : Published m a s1.mem.read8 ws next k := by rw [b1];exact pub
    rw [ite_eq_right (by omega)] at h1
    obtain ⟨s2,h2,p2,b2,v2_0,v2_2,v2_4,v2_11,v2_9,v2_10,v2_12,v2_13,v2_5⟩ := runCount ha he pub1 small h1 v1_0 v1_2 v1_4 v1_11 v1_9 v1_10 v1_12 v1_13 v1_5 v1_8
    have pub2 : Published m a s2.mem.read8 ws next k := by rw [b2];exact pub1
    rw [ite_eq_left end0] at h2
    obtain ⟨s9,h9,p9,b9,v9_0⟩ := runDone ha h2
    exact ⟨s9,h9,p1.join (p2.join (p9)),by rw [b9];exact frame pub2 small,by rw [v9_0,b9];exact ⟨rfl,pub2⟩⟩
  | @full n ws next idx k stop =>
    change k+(n+1) = min a.validators (maximum a) at fuel
    obtain ⟨s1,h1,p1,b1,v1_0,v1_2,v1_4,v1_11,v1_9,v1_10,v1_12,v1_13,v1_5,v1_8⟩ := runBound ha he pub small h g0 g2 g4 g11 g9 g10 g12 g13 g5
    have pub1 : Published m a s1.mem.read8 ws next k := by rw [b1];exact pub
    rw [ite_eq_right (by omega)] at h1
    obtain ⟨s2,h2,p2,b2,v2_0,v2_2,v2_4,v2_11,v2_9,v2_10,v2_12,v2_13,v2_5⟩ := runCount ha he pub1 small h1 v1_0 v1_2 v1_4 v1_11 v1_9 v1_10 v1_12 v1_13 v1_5 v1_8
    have pub2 : Published m a s2.mem.read8 ws next k := by rw [b2];exact pub1
    rw [ite_eq_right (by omega)] at h2
    obtain ⟨s3,h3,p3,b3,v3_0,v3_2,v3_4,v3_11,v3_9,v3_10,v3_12,v3_13,v3_5⟩ := runFull ha he pub2 small valid h2 v2_0 v2_2 v2_4 v2_11 v2_9 v2_10 v2_12 v2_13 v2_5
    have pub3 : Published m a s3.mem.read8 ws next k := by rw [b3];exact pub2
    rw [ite_eq_left stop] at h3
    obtain ⟨s9,h9,p9,b9,v9_0⟩ := runDone ha h3
    exact ⟨s9,h9,p1.join (p2.join (p3.join (p9))),by rw [b9];exact frame pub3 small,by rw [v9_0,b9];exact ⟨rfl,pub3⟩⟩
  | @bad n ws next idx k room bad =>
    change k+(n+1) = min a.validators (maximum a) at fuel
    obtain ⟨s1,h1,p1,b1,v1_0,v1_2,v1_4,v1_11,v1_9,v1_10,v1_12,v1_13,v1_5,v1_8⟩ := runBound ha he pub small h g0 g2 g4 g11 g9 g10 g12 g13 g5
    have pub1 : Published m a s1.mem.read8 ws next k := by rw [b1];exact pub
    rw [ite_eq_right (by omega)] at h1
    obtain ⟨s2,h2,p2,b2,v2_0,v2_2,v2_4,v2_11,v2_9,v2_10,v2_12,v2_13,v2_5⟩ := runCount ha he pub1 small h1 v1_0 v1_2 v1_4 v1_11 v1_9 v1_10 v1_12 v1_13 v1_5 v1_8
    have pub2 : Published m a s2.mem.read8 ws next k := by rw [b2];exact pub1
    rw [ite_eq_right (by omega)] at h2
    obtain ⟨s3,h3,p3,b3,v3_0,v3_2,v3_4,v3_11,v3_9,v3_10,v3_12,v3_13,v3_5⟩ := runFull ha he pub2 small valid h2 v2_0 v2_2 v2_4 v2_11 v2_9 v2_10 v2_12 v2_13 v2_5
    have pub3 : Published m a s3.mem.read8 ws next k := by rw [b3];exact pub2
    rw [ite_eq_right (Nat.not_le.mpr room)] at h3
    obtain ⟨s4,h4,p4,b4,v4_0,v4_2,v4_4,v4_11,v4_9,v4_10,v4_12,v4_13,v4_5⟩ := runValid ha he pub3 small hi0 h3 v3_0 v3_2 v3_4 v3_11 v3_9 v3_10 v3_12 v3_13 v3_5
    have pub4 : Published m a s4.mem.read8 ws next k := by rw [b4];exact pub3
    rw [ite_eq_left bad] at h4
    obtain ⟨s9,h9,p9,b9,v9_0⟩ := runBad ha h4
    exact ⟨s9,h9,p1.join (p2.join (p3.join (p4.join (p9)))),by rw [b9];exact frame pub4 small,by rw [v9_0];rfl⟩
  | @overflow n ws next idx k l room hi step =>
    change k+(n+1) = min a.validators (maximum a) at fuel
    obtain ⟨s1,h1,p1,b1,v1_0,v1_2,v1_4,v1_11,v1_9,v1_10,v1_12,v1_13,v1_5,v1_8⟩ := runBound ha he pub small h g0 g2 g4 g11 g9 g10 g12 g13 g5
    have pub1 : Published m a s1.mem.read8 ws next k := by rw [b1];exact pub
    rw [ite_eq_right (by omega)] at h1
    obtain ⟨s2,h2,p2,b2,v2_0,v2_2,v2_4,v2_11,v2_9,v2_10,v2_12,v2_13,v2_5⟩ := runCount ha he pub1 small h1 v1_0 v1_2 v1_4 v1_11 v1_9 v1_10 v1_12 v1_13 v1_5 v1_8
    have pub2 : Published m a s2.mem.read8 ws next k := by rw [b2];exact pub1
    rw [ite_eq_right (by omega)] at h2
    obtain ⟨s3,h3,p3,b3,v3_0,v3_2,v3_4,v3_11,v3_9,v3_10,v3_12,v3_13,v3_5⟩ := runFull ha he pub2 small valid h2 v2_0 v2_2 v2_4 v2_11 v2_9 v2_10 v2_12 v2_13 v2_5
    have pub3 : Published m a s3.mem.read8 ws next k := by rw [b3];exact pub2
    rw [ite_eq_right (Nat.not_le.mpr room)] at h3
    obtain ⟨s4,h4,p4,b4,v4_0,v4_2,v4_4,v4_11,v4_9,v4_10,v4_12,v4_13,v4_5⟩ := runValid ha he pub3 small hi0 h3 v3_0 v3_2 v3_4 v3_11 v3_9 v3_10 v3_12 v3_13 v3_5
    have pub4 : Published m a s4.mem.read8 ws next k := by rw [b4];exact pub3
    rw [ite_eq_right (Nat.not_le.mpr hi)] at h4
    obtain ⟨s5,h5,p5,b5,v5_0,v5_2,v5_4,v5_11,v5_9,v5_10,v5_12,v5_13,v5_5,v5_7,v5_1,v5_3,v5_6⟩ := runOpen ha he pub4 small hi h4 v4_0 v4_2 v4_4 v4_11 v4_9 v4_10 v4_12 v4_13 v4_5
    have pub5 : Published m a s5.mem.read8 ws next k := by rw [b5];exact pub4
    obtain ⟨s6,h6,p6,b6,info⟩ := visit ha he step hi (by omega) pub5 small h5 v5_0 v5_2 v5_4 v5_11 v5_9 v5_10 v5_12 v5_13 v5_5 v5_7 v5_1 v5_3 v5_6
    obtain ⟨s9,h9,p9,b9,v9_0⟩ := runOverflow ha h6
    have tail : Segment e s5 s9 (eventsLog e a (l++[.overflow])) := by rw [appLog];exact p6.join p9
    exact ⟨s9,h9,p1.join (p2.join (p3.join (p4.join (p5.join (tail))))),by rw [b9];exact b6,by rw [v9_0];rfl⟩
  | @more n ws next idx k l r v ans room hi step rest ih =>
    change k+(n+1) = min a.validators (maximum a) at fuel
    obtain ⟨s1,h1,p1,b1,v1_0,v1_2,v1_4,v1_11,v1_9,v1_10,v1_12,v1_13,v1_5,v1_8⟩ := runBound ha he pub small h g0 g2 g4 g11 g9 g10 g12 g13 g5
    have pub1 : Published m a s1.mem.read8 ws next k := by rw [b1];exact pub
    rw [ite_eq_right (by omega)] at h1
    obtain ⟨s2,h2,p2,b2,v2_0,v2_2,v2_4,v2_11,v2_9,v2_10,v2_12,v2_13,v2_5⟩ := runCount ha he pub1 small h1 v1_0 v1_2 v1_4 v1_11 v1_9 v1_10 v1_12 v1_13 v1_5 v1_8
    have pub2 : Published m a s2.mem.read8 ws next k := by rw [b2];exact pub1
    rw [ite_eq_right (by omega)] at h2
    obtain ⟨s3,h3,p3,b3,v3_0,v3_2,v3_4,v3_11,v3_9,v3_10,v3_12,v3_13,v3_5⟩ := runFull ha he pub2 small valid h2 v2_0 v2_2 v2_4 v2_11 v2_9 v2_10 v2_12 v2_13 v2_5
    have pub3 : Published m a s3.mem.read8 ws next k := by rw [b3];exact pub2
    rw [ite_eq_right (Nat.not_le.mpr room)] at h3
    obtain ⟨s4,h4,p4,b4,v4_0,v4_2,v4_4,v4_11,v4_9,v4_10,v4_12,v4_13,v4_5⟩ := runValid ha he pub3 small hi0 h3 v3_0 v3_2 v3_4 v3_11 v3_9 v3_10 v3_12 v3_13 v3_5
    have pub4 : Published m a s4.mem.read8 ws next k := by rw [b4];exact pub3
    rw [ite_eq_right (Nat.not_le.mpr hi)] at h4
    obtain ⟨s5,h5,p5,b5,v5_0,v5_2,v5_4,v5_11,v5_9,v5_10,v5_12,v5_13,v5_5,v5_7,v5_1,v5_3,v5_6⟩ := runOpen ha he pub4 small hi h4 v4_0 v4_2 v4_4 v4_11 v4_9 v4_10 v4_12 v4_13 v4_5
    have pub5 : Published m a s5.mem.read8 ws next k := by rw [b5];exact pub4
    obtain ⟨s6,h6,p6,b6,info⟩ := visit ha he step hi (by omega) pub5 small h5 v5_0 v5_2 v5_4 v5_11 v5_9 v5_10 v5_12 v5_13 v5_5 v5_7 v5_1 v5_3 v5_6
    obtain ⟨pub6,v6_0,v6_2,v6_4,v6_11,v6_9,v6_10,v6_12,v6_13,v6_5⟩ := info _ rfl
    have room' := step.size
    have len := he.validatorsLt
    obtain ⟨s7,h7,p7,b7,v7_0,v7_2,v7_4,v7_11,v7_9,v7_10,v7_12,v7_13,v7_5⟩ := advanceIndex ha he hi (by omega) pub6 (by omega) h6 v6_0 v6_2 v6_4 v6_11 v6_9 v6_10 v6_12 v6_13 v6_5
    obtain ⟨s8,h8,p8,b8,endOk⟩ := ih (by change k+1+n = min a.validators (maximum a);omega) (by unfold advance;split <;> omega) b7 (by omega) h7 v7_0 v7_2 v7_4 v7_11 v7_9 v7_10 v7_12 v7_13 v7_5
    have tail : Segment e s5 s8 (eventsLog e a (l++(advanceSteps a idx++r))) := by rw [appLog,appLog];exact p6.join (p7.join (p8))
    exact ⟨s8,h8,p1.join (p2.join (p3.join (p4.join (p5.join (tail))))),b8,endOk⟩

end Lantern.Proofs.ARM64.GetValidatorsSweepWithdrawals
