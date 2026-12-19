import LanternProofs.ARM64.GetValidatorsSweepWithdrawals.Issue
import LanternProofs.ValidatorSweepAmounts
import LanternProofs.GetValidatorsSweepWithdrawals
import LanternProofs.ARM64.GetValidatorsSweepWithdrawals.Threshold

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

theorem pick (ha : admitted e m a) (he : Entry m a)
    (select : Select m a idx ws next sum choice path) (hi : idx < a.validators)
    (space : ws.size < limit a)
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
    ∃ t, Ready e (if choice.isSome then 157 else 173) t ∧
      Segment e s t (eventsLog e a (path)) ∧
      Lantern.Proofs.GetValidatorsSweepWithdrawals.Frame m a t.mem.read8 ∧
      (∀ z, choice = some z → Published m a t.mem.read8 z.1 z.2 k ∧
      get t 0 = addr (a.state) ∧
      get t 2 = addr (a.prior) ∧
      get t 4 = addr (a.out) ∧
      get t 11 = addr (a.used) ∧
      get t 9 = addr (field a) ∧
      get t 10 = addr (a.validators) ∧
      get t 12 = addr (maximum a) ∧
      get t 13 = addr (epoch a) ∧
      get t 5 = addr (idx)) := by
  cases select with
  | under bad =>
    obtain ⟨s1,h1,p1,b1,v1_0,v1_2,v1_4,v1_11,v1_9,v1_10,v1_12,v1_13,v1_5,v1_7,v1_1,v1_8⟩ := runBalance ha he pub small hi h g0 g2 g4 g11 g9 g10 g12 g13 g5 g7 g1
    have pub1 : Published m a s1.mem.read8 ws next k := by rw [b1];exact pub
    rw [ite_eq_left bad] at h1
    exact ⟨s1,h1,p1,frame pub1 small,by simp⟩
  | reject safe no =>
    obtain ⟨s1,h1,p1,b1,v1_0,v1_2,v1_4,v1_11,v1_9,v1_10,v1_12,v1_13,v1_5,v1_7,v1_1,v1_3⟩ := credentialsPath ha he safe hi pub small h g0 g2 g4 g11 g9 g10 g12 g13 g5 g7 g1
    rw [ite_eq_right no] at h1
    exact ⟨s1,h1,p1,frame b1 small,by intro z hz;cases hz;exact ⟨b1,v1_0,v1_2,v1_4,v1_11,v1_9,v1_10,v1_12,v1_13,v1_5⟩⟩
  | empty safe yes now zero =>
    obtain ⟨s1,h1,p1,b1,v1_0,v1_2,v1_4,v1_11,v1_9,v1_10,v1_12,v1_13,v1_5,v1_7,v1_1,v1_3⟩ := credentialsPath ha he safe hi pub small h g0 g2 g4 g11 g9 g10 g12 g13 g5 g7 g1
    rw [ite_eq_left yes] at h1
    obtain ⟨s2,h2,p2,b2,v2_0,v2_2,v2_4,v2_11,v2_9,v2_10,v2_12,v2_13,v2_5,v2_7,v2_1,v2_3⟩ := runDue (amount:=net m a idx sum) ha he b1 small hi h1 v1_0 v1_2 v1_4 v1_11 v1_9 v1_10 v1_12 v1_13 v1_5 v1_7 v1_1 v1_3
    have pub2 : Published m a s2.mem.read8 ws next k := by rw [b2];exact b1
    rw [ite_eq_right (Nat.not_lt.mpr now)] at h2
    obtain ⟨s3,h3,p3,b3,v3_0,v3_2,v3_4,v3_11,v3_9,v3_10,v3_12,v3_13,v3_5,v3_7,v3_1,v3_3⟩ := runPositive (amount:=net m a idx sum) ha he pub2 small h2 v2_0 v2_2 v2_4 v2_11 v2_9 v2_10 v2_12 v2_13 v2_5 v2_7 v2_1 v2_3
    have pub3 : Published m a s3.mem.read8 ws next k := by rw [b3];exact pub2
    rw [ite_eq_left zero] at h3
    exact ⟨s3,h3,(by rw [appLog];exact p1.join (p2.join (p3))),frame pub3 small,by intro z hz;cases hz;exact ⟨pub3,v3_0,v3_2,v3_4,v3_11,v3_9,v3_10,v3_12,v3_13,v3_5⟩⟩
  | full safe yes now pos send =>
    obtain ⟨s1,h1,p1,b1,v1_0,v1_2,v1_4,v1_11,v1_9,v1_10,v1_12,v1_13,v1_5,v1_7,v1_1,v1_3⟩ := credentialsPath ha he safe hi pub small h g0 g2 g4 g11 g9 g10 g12 g13 g5 g7 g1
    rw [ite_eq_left yes] at h1
    obtain ⟨s2,h2,p2,b2,v2_0,v2_2,v2_4,v2_11,v2_9,v2_10,v2_12,v2_13,v2_5,v2_7,v2_1,v2_3⟩ := runDue (amount:=net m a idx sum) ha he b1 small hi h1 v1_0 v1_2 v1_4 v1_11 v1_9 v1_10 v1_12 v1_13 v1_5 v1_7 v1_1 v1_3
    have pub2 : Published m a s2.mem.read8 ws next k := by rw [b2];exact b1
    rw [ite_eq_right (Nat.not_lt.mpr now)] at h2
    obtain ⟨s3,h3,p3,b3,v3_0,v3_2,v3_4,v3_11,v3_9,v3_10,v3_12,v3_13,v3_5,v3_7,v3_1,v3_3⟩ := runPositive (amount:=net m a idx sum) ha he pub2 small h2 v2_0 v2_2 v2_4 v2_11 v2_9 v2_10 v2_12 v2_13 v2_5 v2_7 v2_1 v2_3
    have pub3 : Published m a s3.mem.read8 ws next k := by rw [b3];exact pub2
    rw [ite_eq_right pos] at h3
    obtain ⟨s4,h4,p4,b4,v4_0,v4_2,v4_4,v4_11,v4_9,v4_10,v4_12,v4_13,v4_5,v4_7,v4_1,v4_3⟩ := runDirect (amount:=net m a idx sum) ha he pub3 small h3 v3_0 v3_2 v3_4 v3_11 v3_9 v3_10 v3_12 v3_13 v3_5 v3_7 v3_1 v3_3
    have pub4 : Published m a s4.mem.read8 ws next k := by rw [b4];exact pub3
    obtain ⟨s6,h6,p6,b6,final⟩ := issuePayment ha he send hi space pub4 small h4 v4_0 v4_2 v4_4 v4_11 v4_9 v4_10 v4_12 v4_13 v4_5 v4_7 v4_1 v4_3
    exact ⟨s6,h6,(by simp only [List.append_assoc,List.cons_append,List.nil_append];rw [appLog];exact p1.join (p2.join (p3.join (p4.join (p6))))),b6,final⟩
  | different safe yes early off =>
    obtain ⟨s1,h1,p1,b1,v1_0,v1_2,v1_4,v1_11,v1_9,v1_10,v1_12,v1_13,v1_5,v1_7,v1_1,v1_3,v1_6⟩ := capPath ha he safe hi yes early pub small h g0 g2 g4 g11 g9 g10 g12 g13 g5 g7 g1
    rw [ite_eq_left off] at h1
    exact ⟨s1,h1,p1,frame b1 small,by intro z hz;cases hz;exact ⟨b1,v1_0,v1_2,v1_4,v1_11,v1_9,v1_10,v1_12,v1_13,v1_5⟩⟩
  | low safe yes early eq low =>
    obtain ⟨s1,h1,p1,b1,v1_0,v1_2,v1_4,v1_11,v1_9,v1_10,v1_12,v1_13,v1_5,v1_7,v1_1,v1_3,v1_6⟩ := capPath ha he safe hi yes early pub small h g0 g2 g4 g11 g9 g10 g12 g13 g5 g7 g1
    rw [ite_eq_right (fun h => h eq)] at h1
    obtain ⟨s2,h2,p2,b2,v2_0,v2_2,v2_4,v2_11,v2_9,v2_10,v2_12,v2_13,v2_5,v2_7,v2_1,v2_3,v2_6⟩ := runExcess (amount:=net m a idx sum) ha he b1 small h1 v1_0 v1_2 v1_4 v1_11 v1_9 v1_10 v1_12 v1_13 v1_5 v1_7 v1_1 v1_3 v1_6
    have pub2 : Published m a s2.mem.read8 ws next k := by rw [b2];exact b1
    rw [ite_eq_left low] at h2
    exact ⟨s2,h2,(by rw [appLog];exact p1.join (p2)),frame pub2 small,by intro z hz;cases hz;exact ⟨pub2,v2_0,v2_2,v2_4,v2_11,v2_9,v2_10,v2_12,v2_13,v2_5⟩⟩
  | extra safe yes early eq more send =>
    obtain ⟨s1,h1,p1,b1,v1_0,v1_2,v1_4,v1_11,v1_9,v1_10,v1_12,v1_13,v1_5,v1_7,v1_1,v1_3,v1_6⟩ := capPath ha he safe hi yes early pub small h g0 g2 g4 g11 g9 g10 g12 g13 g5 g7 g1
    rw [ite_eq_right (fun h => h eq)] at h1
    obtain ⟨s2,h2,p2,b2,v2_0,v2_2,v2_4,v2_11,v2_9,v2_10,v2_12,v2_13,v2_5,v2_7,v2_1,v2_3,v2_6⟩ := runExcess (amount:=net m a idx sum) ha he b1 small h1 v1_0 v1_2 v1_4 v1_11 v1_9 v1_10 v1_12 v1_13 v1_5 v1_7 v1_1 v1_3 v1_6
    have pub2 : Published m a s2.mem.read8 ws next k := by rw [b2];exact b1
    rw [ite_eq_right (Nat.not_le.mpr more)] at h2
    obtain ⟨s3,h3,p3,b3,v3_0,v3_2,v3_4,v3_11,v3_9,v3_10,v3_12,v3_13,v3_5,v3_7,v3_1,v3_3⟩ := runReduce (amount:=net m a idx sum) ha he pub2 small more h2 v2_0 v2_2 v2_4 v2_11 v2_9 v2_10 v2_12 v2_13 v2_5 v2_7 v2_1 v2_3 v2_6
    have pub3 : Published m a s3.mem.read8 ws next k := by rw [b3];exact pub2
    obtain ⟨s6,h6,p6,b6,final⟩ := issuePayment ha he send hi space pub3 small h3 v3_0 v3_2 v3_4 v3_11 v3_9 v3_10 v3_12 v3_13 v3_5 v3_7 v3_1 v3_3
    exact ⟨s6,h6,(by simp only [List.append_assoc,List.cons_append,List.nil_append];rw [appLog];exact p1.join (p2.join (p3.join (p6)))),b6,final⟩

theorem visit (ha : admitted e m a) (he : Entry m a)
    (turn : Turn m a idx ws next choice path) (hi : idx < a.validators)
    (space : ws.size < limit a)
    (pub : Published m a s.mem.read8 ws next k) (small : ws.size ≤ limit a)
    (h : Ready e 40 s)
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
    (g1 : get s 1 = addr (0))
    (g3 : get s 3 = addr (a.prior))
    (g6 : get s 6 = addr (a.used)) :
    ∃ t, Ready e (if choice.isSome then 157 else 173) t ∧
      Segment e s t (eventsLog e a (path)) ∧
      Lantern.Proofs.GetValidatorsSweepWithdrawals.Frame m a t.mem.read8 ∧
      (∀ z, choice = some z → Published m a t.mem.read8 z.1 z.2 k ∧
      get t 0 = addr (a.state) ∧
      get t 2 = addr (a.prior) ∧
      get t 4 = addr (a.out) ∧
      get t 11 = addr (a.used) ∧
      get t 9 = addr (field a) ∧
      get t 10 = addr (a.validators) ∧
      get t 12 = addr (maximum a) ∧
      get t 13 = addr (epoch a) ∧
      get t 5 = addr (idx)) := by
  cases turn with
  | fail total =>
    obtain ⟨s1,h1,p1,b1,regs⟩ := sumAll ha he total pub small h g0 g2 g4 g11 g9 g10 g12 g13 g5 g7 g1 g3 g6
    exact ⟨s1,h1,p1,frame b1 small,by simp⟩
  | ok total select =>
    obtain ⟨s1,h1,p1,b1,regs⟩ := sumAll ha he total pub small h g0 g2 g4 g11 g9 g10 g12 g13 g5 g7 g1 g3 g6
    obtain ⟨v1_0,v1_2,v1_4,v1_11,v1_9,v1_10,v1_12,v1_13,v1_5,v1_7,v1_1⟩ := regs _ rfl
    obtain ⟨s2,h2,p2,b2,final⟩ := pick ha he select hi space b1 small h1 v1_0 v1_2 v1_4 v1_11 v1_9 v1_10 v1_12 v1_13 v1_5 v1_7 v1_1
    exact ⟨s2,h2,(by rw [appLog];exact p1.join p2),b2,final⟩

end Lantern.Proofs.ARM64.GetValidatorsSweepWithdrawals
