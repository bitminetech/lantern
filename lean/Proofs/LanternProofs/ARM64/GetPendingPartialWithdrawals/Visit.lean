import LanternProofs.ARM64.GetPendingPartialWithdrawals.Sum
import LanternProofs.PartialSweepAmounts
import LanternProofs.GetPendingPartialWithdrawals
import LanternProofs.ARM64.GetPendingPartialWithdrawals.ClipPath

namespace Lantern.Proofs.ARM64.GetPendingPartialWithdrawals

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.GetPendingPartialWithdrawals
open Lantern.Proofs.GetPendingPartialWithdrawals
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
    (select : Select m a k idx ws next sum choice path) (hi : idx < a.validators)
    (hq : k < a.queued) (space : ws.size < limit a)
    (pub : Published m a s.mem.read8 ws next k) (small : ws.size ≤ limit a)
    (h : Ready e 68 s)
    (g0 : get s 0 = addr (a.state))
    (g2 : get s 2 = addr (a.prior))
    (g4 : get s 4 = addr (a.out))
    (g11 : get s 11 = addr (a.used))
    (g9 : get s 9 = addr (field a))
    (g10 : get s 10 = addr (a.validators))
    (g12 : get s 12 = addr (a.queued))
    (g13 : get s 13 = addr (epoch a))
    (g5 : get s 5 = addr (pending a k))
    (g7 : get s 7 = addr (idx))
    (g1 : get s 1 = addr (sum.toNat)) :
    ∃ t, Ready e (if choice.isSome then 155 else 168) t ∧
      Segment e s t (eventsLog e a (path)) ∧
      Lantern.Proofs.GetPendingPartialWithdrawals.Frame m a t.mem.read8 ∧
      (∀ z, choice = some z → Published m a t.mem.read8 z.1 z.2 k ∧
      get t 0 = addr (a.state) ∧
      get t 2 = addr (a.prior) ∧
      get t 4 = addr (a.out) ∧
      get t 11 = addr (a.used) ∧
      get t 9 = addr (field a) ∧
      get t 10 = addr (a.validators) ∧
      get t 12 = addr (a.queued) ∧
      get t 13 = addr (epoch a) ∧
      get t 5 = addr (pending a k)) := by
  cases select with
  | under bad =>
    obtain ⟨s1,h1,p1,b1,v1_0,v1_2,v1_4,v1_11,v1_9,v1_10,v1_12,v1_13,v1_5,v1_7,v1_1,v1_8⟩ := runBalance ha he pub small hi h g0 g2 g4 g11 g9 g10 g12 g13 g5 g7 g1
    have pub1 : Published m a s1.mem.read8 ws next k := by rw [b1];exact pub
    rw [ite_eq_left bad] at h1
    exact ⟨s1,h1,p1,frame pub1 small,by simp⟩
  | gone safe off =>
    obtain ⟨s1,h1,p1,b1,v1_0,v1_2,v1_4,v1_11,v1_9,v1_10,v1_12,v1_13,v1_5,v1_7,v1_1,v1_8⟩ := runBalance ha he pub small hi h g0 g2 g4 g11 g9 g10 g12 g13 g5 g7 g1
    have pub1 : Published m a s1.mem.read8 ws next k := by rw [b1];exact pub
    rw [ite_eq_right (Nat.not_lt.mpr safe)] at h1
    obtain ⟨s2,h2,p2,b2,v2_0,v2_2,v2_4,v2_11,v2_9,v2_10,v2_12,v2_13,v2_5,v2_7,v2_1,v2_3⟩ := runExitTest ha he pub1 small safe hi h1 v1_0 v1_2 v1_4 v1_11 v1_9 v1_10 v1_12 v1_13 v1_5 v1_7 v1_1 v1_8
    have pub2 : Published m a s2.mem.read8 ws next k := by rw [b2];exact pub1
    rw [ite_eq_left off] at h2
    exact ⟨s2,h2,p1.join (p2),frame pub2 small,by intro z hz;cases hz;exact ⟨pub2,v2_0,v2_2,v2_4,v2_11,v2_9,v2_10,v2_12,v2_13,v2_5⟩⟩
  | short safe live low =>
    obtain ⟨s1,h1,p1,b1,v1_0,v1_2,v1_4,v1_11,v1_9,v1_10,v1_12,v1_13,v1_5,v1_7,v1_1,v1_8⟩ := runBalance ha he pub small hi h g0 g2 g4 g11 g9 g10 g12 g13 g5 g7 g1
    have pub1 : Published m a s1.mem.read8 ws next k := by rw [b1];exact pub
    rw [ite_eq_right (Nat.not_lt.mpr safe)] at h1
    obtain ⟨s2,h2,p2,b2,v2_0,v2_2,v2_4,v2_11,v2_9,v2_10,v2_12,v2_13,v2_5,v2_7,v2_1,v2_3⟩ := runExitTest ha he pub1 small safe hi h1 v1_0 v1_2 v1_4 v1_11 v1_9 v1_10 v1_12 v1_13 v1_5 v1_7 v1_1 v1_8
    have pub2 : Published m a s2.mem.read8 ws next k := by rw [b2];exact pub1
    rw [ite_eq_right (fun ne => ne live)] at h2
    obtain ⟨s3,h3,p3,b3,v3_0,v3_2,v3_4,v3_11,v3_9,v3_10,v3_12,v3_13,v3_5,v3_7,v3_1,v3_3,v3_6⟩ := runEffectiveTest (amount:=net m a idx sum) ha he pub2 small hi h2 v2_0 v2_2 v2_4 v2_11 v2_9 v2_10 v2_12 v2_13 v2_5 v2_7 v2_1 v2_3
    have pub3 : Published m a s3.mem.read8 ws next k := by rw [b3];exact pub2
    rw [ite_eq_left low] at h3
    exact ⟨s3,h3,p1.join (p2.join (p3)),frame pub3 small,by intro z hz;cases hz;exact ⟨pub3,v3_0,v3_2,v3_4,v3_11,v3_9,v3_10,v3_12,v3_13,v3_5⟩⟩
  | low safe live ok smallAmt =>
    obtain ⟨s1,h1,p1,b1,v1_0,v1_2,v1_4,v1_11,v1_9,v1_10,v1_12,v1_13,v1_5,v1_7,v1_1,v1_8⟩ := runBalance ha he pub small hi h g0 g2 g4 g11 g9 g10 g12 g13 g5 g7 g1
    have pub1 : Published m a s1.mem.read8 ws next k := by rw [b1];exact pub
    rw [ite_eq_right (Nat.not_lt.mpr safe)] at h1
    obtain ⟨s2,h2,p2,b2,v2_0,v2_2,v2_4,v2_11,v2_9,v2_10,v2_12,v2_13,v2_5,v2_7,v2_1,v2_3⟩ := runExitTest ha he pub1 small safe hi h1 v1_0 v1_2 v1_4 v1_11 v1_9 v1_10 v1_12 v1_13 v1_5 v1_7 v1_1 v1_8
    have pub2 : Published m a s2.mem.read8 ws next k := by rw [b2];exact pub1
    rw [ite_eq_right (fun ne => ne live)] at h2
    obtain ⟨s3,h3,p3,b3,v3_0,v3_2,v3_4,v3_11,v3_9,v3_10,v3_12,v3_13,v3_5,v3_7,v3_1,v3_3,v3_6⟩ := runEffectiveTest (amount:=net m a idx sum) ha he pub2 small hi h2 v2_0 v2_2 v2_4 v2_11 v2_9 v2_10 v2_12 v2_13 v2_5 v2_7 v2_1 v2_3
    have pub3 : Published m a s3.mem.read8 ws next k := by rw [b3];exact pub2
    rw [ite_eq_right (Nat.not_lt.mpr ok)] at h3
    obtain ⟨s4,h4,p4,b4,v4_0,v4_2,v4_4,v4_11,v4_9,v4_10,v4_12,v4_13,v4_5,v4_7,v4_1,v4_3,v4_6⟩ := runExcess (amount:=net m a idx sum) ha he pub3 small h3 v3_0 v3_2 v3_4 v3_11 v3_9 v3_10 v3_12 v3_13 v3_5 v3_7 v3_1 v3_3 v3_6
    have pub4 : Published m a s4.mem.read8 ws next k := by rw [b4];exact pub3
    rw [ite_eq_left smallAmt] at h4
    exact ⟨s4,h4,p1.join (p2.join (p3.join (p4))),frame pub4 small,by intro z hz;cases hz;exact ⟨pub4,v4_0,v4_2,v4_4,v4_11,v4_9,v4_10,v4_12,v4_13,v4_5⟩⟩
  | extra safe live ok more send =>
    obtain ⟨s1,h1,p1,b1,v1_0,v1_2,v1_4,v1_11,v1_9,v1_10,v1_12,v1_13,v1_5,v1_7,v1_1,v1_8⟩ := runBalance ha he pub small hi h g0 g2 g4 g11 g9 g10 g12 g13 g5 g7 g1
    have pub1 : Published m a s1.mem.read8 ws next k := by rw [b1];exact pub
    rw [ite_eq_right (Nat.not_lt.mpr safe)] at h1
    obtain ⟨s2,h2,p2,b2,v2_0,v2_2,v2_4,v2_11,v2_9,v2_10,v2_12,v2_13,v2_5,v2_7,v2_1,v2_3⟩ := runExitTest ha he pub1 small safe hi h1 v1_0 v1_2 v1_4 v1_11 v1_9 v1_10 v1_12 v1_13 v1_5 v1_7 v1_1 v1_8
    have pub2 : Published m a s2.mem.read8 ws next k := by rw [b2];exact pub1
    rw [ite_eq_right (fun ne => ne live)] at h2
    obtain ⟨s3,h3,p3,b3,v3_0,v3_2,v3_4,v3_11,v3_9,v3_10,v3_12,v3_13,v3_5,v3_7,v3_1,v3_3,v3_6⟩ := runEffectiveTest (amount:=net m a idx sum) ha he pub2 small hi h2 v2_0 v2_2 v2_4 v2_11 v2_9 v2_10 v2_12 v2_13 v2_5 v2_7 v2_1 v2_3
    have pub3 : Published m a s3.mem.read8 ws next k := by rw [b3];exact pub2
    rw [ite_eq_right (Nat.not_lt.mpr ok)] at h3
    obtain ⟨s4,h4,p4,b4,v4_0,v4_2,v4_4,v4_11,v4_9,v4_10,v4_12,v4_13,v4_5,v4_7,v4_1,v4_3,v4_6⟩ := runExcess (amount:=net m a idx sum) ha he pub3 small h3 v3_0 v3_2 v3_4 v3_11 v3_9 v3_10 v3_12 v3_13 v3_5 v3_7 v3_1 v3_3 v3_6
    have pub4 : Published m a s4.mem.read8 ws next k := by rw [b4];exact pub3
    rw [ite_eq_right (Nat.not_le.mpr more)] at h4
    obtain ⟨s5,h5,p5,b5,v5_0,v5_2,v5_4,v5_11,v5_9,v5_10,v5_12,v5_13,v5_5,v5_7,v5_1,v5_3⟩ := clipPath ha he hq more pub4 small h4 v4_0 v4_2 v4_4 v4_11 v4_9 v4_10 v4_12 v4_13 v4_5 v4_7 v4_1 v4_3 v4_6
    obtain ⟨s6,h6,p6,b6,final⟩ := issuePayment ha he send hi space b5 small h5 v5_0 v5_2 v5_4 v5_11 v5_9 v5_10 v5_12 v5_13 v5_5 v5_7 v5_1 v5_3
    have tail := p5.join p6
    rw [← appLog] at tail
    exact ⟨s6,h6,p1.join (p2.join (p3.join (p4.join (tail)))),b6,final⟩

theorem visit (ha : admitted e m a) (he : Entry m a)
    (turn : Turn m a k idx ws next choice path) (hi : idx < a.validators)
    (hq : k < a.queued) (space : ws.size < limit a)
    (pub : Published m a s.mem.read8 ws next k) (small : ws.size ≤ limit a)
    (h : Ready e 44 s)
    (g0 : get s 0 = addr (a.state))
    (g2 : get s 2 = addr (a.prior))
    (g4 : get s 4 = addr (a.out))
    (g11 : get s 11 = addr (a.used))
    (g9 : get s 9 = addr (field a))
    (g10 : get s 10 = addr (a.validators))
    (g12 : get s 12 = addr (a.queued))
    (g13 : get s 13 = addr (epoch a))
    (g5 : get s 5 = addr (pending a k))
    (g7 : get s 7 = addr (idx))
    (g1 : get s 1 = addr (0))
    (g3 : get s 3 = addr (a.prior))
    (g6 : get s 6 = addr (a.used)) :
    ∃ t, Ready e (if choice.isSome then 155 else 168) t ∧
      Segment e s t (eventsLog e a (path)) ∧
      Lantern.Proofs.GetPendingPartialWithdrawals.Frame m a t.mem.read8 ∧
      (∀ z, choice = some z → Published m a t.mem.read8 z.1 z.2 k ∧
      get t 0 = addr (a.state) ∧
      get t 2 = addr (a.prior) ∧
      get t 4 = addr (a.out) ∧
      get t 11 = addr (a.used) ∧
      get t 9 = addr (field a) ∧
      get t 10 = addr (a.validators) ∧
      get t 12 = addr (a.queued) ∧
      get t 13 = addr (epoch a) ∧
      get t 5 = addr (pending a k)) := by
  cases turn with
  | fail total =>
    obtain ⟨s1,h1,p1,b1,regs⟩ := sumAll ha he total pub small h g0 g2 g4 g11 g9 g10 g12 g13 g5 g7 g1 g3 g6
    exact ⟨s1,h1,p1,frame b1 small,by simp⟩
  | ok total select =>
    obtain ⟨s1,h1,p1,b1,regs⟩ := sumAll ha he total pub small h g0 g2 g4 g11 g9 g10 g12 g13 g5 g7 g1 g3 g6
    obtain ⟨v1_0,v1_2,v1_4,v1_11,v1_9,v1_10,v1_12,v1_13,v1_5,v1_7,v1_1⟩ := regs _ rfl
    obtain ⟨s2,h2,p2,b2,final⟩ := pick ha he select hi hq space b1 small h1 v1_0 v1_2 v1_4 v1_11 v1_9 v1_10 v1_12 v1_13 v1_5 v1_7 v1_1
    exact ⟨s2,h2,(by rw [appLog];exact p1.join p2),b2,final⟩

end Lantern.Proofs.ARM64.GetPendingPartialWithdrawals
