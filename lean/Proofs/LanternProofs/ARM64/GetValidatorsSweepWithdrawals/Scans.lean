import LanternProofs.ValidatorSweepAmounts
import LanternProofs.GetValidatorsSweepWithdrawals
import LanternProofs.ARM64.GetValidatorsSweepWithdrawals.Logs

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

theorem scanP (ha : admitted e m a) (he : Entry m a)
    (scan : Scan true idx j xs sum res path)
    (tail : (prior m a).toList.drop j = xs)
    (fit : xs.length < 2^64)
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
    (g1 : get s 1 = addr (sum.toNat))
    (g3 : get s 3 = addr (cursor a j))
    (g6 : get s 6 = addr (xs.length)) :
    ∃ t, Ready e (if res.isSome then 51 else 173) t ∧
      Segment e s t (eventsLog e a (path)) ∧
      Published m a t.mem.read8 ws next k ∧
      (∀ v0, res = some v0 →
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
      get t 1 = addr (v0.toNat)) := by
  induction scan generalizing s with
  | stop =>
    obtain ⟨s1,h1,p1,b1,v1_0,v1_2,v1_4,v1_11,v1_9,v1_10,v1_12,v1_13,v1_5,v1_7,v1_1,v1_3,v1_6⟩ := runPT ha he pub small fit h g0 g2 g4 g11 g9 g10 g12 g13 g5 g7 g1 g3 g6
    have pub1 : Published m a s1.mem.read8 ws next k := by rw [b1];exact pub
    rw [ite_eq_left (show ([] : List Withdrawal).length = 0 from rfl)] at h1
    refine ⟨s1,h1,p1,pub1,?_⟩
    intro v0 eq
    cases eq
    exact ⟨v1_0,v1_2,v1_4,v1_11,v1_9,v1_10,v1_12,v1_13,v1_5,v1_7,v1_1⟩
  | @skip j w xs sum res log ne rest ih =>
    obtain ⟨s1,h1,p1,b1,v1_0,v1_2,v1_4,v1_11,v1_9,v1_10,v1_12,v1_13,v1_5,v1_7,v1_1,v1_3,v1_6⟩ := runPT (j:=j) (idx:=idx) ha he pub small fit h g0 g2 g4 g11 g9 g10 g12 g13 g5 g7 g1 g3 g6
    have pub1 : Published m a s1.mem.read8 ws next k := by rw [b1];exact pub
    rw [ite_eq_right (show (w::xs).length ≠ 0 by simp)] at h1
    have row : (prior m a)[j]? = some w := by
      have q := congrArg (fun x : List Withdrawal => x[0]?) tail
      simpa only [List.getElem?_drop,Nat.add_zero,Array.getElem?_toList,List.getElem?_cons_zero] using q
    obtain ⟨s2,h2,p2,b2,v2_0,v2_2,v2_4,v2_11,v2_9,v2_10,v2_12,v2_13,v2_5,v2_7,v2_1,v2_3,v2_6⟩ := runPK (n:=xs.length) ha he pub1 small row h1 v1_0 v1_2 v1_4 v1_11 v1_9 v1_10 v1_12 v1_13 v1_5 v1_7 v1_1 v1_3 v1_6
    have pub2 : Published m a s2.mem.read8 ws next k := by rw [b2];exact pub1
    rw [ite_eq_left ne] at h2
    obtain ⟨s4,h4,p4,b4,v4_0,v4_2,v4_4,v4_11,v4_9,v4_10,v4_12,v4_13,v4_5,v4_7,v4_1,v4_3,v4_6⟩ := runPN ha he pub2 small h2 v2_0 v2_2 v2_4 v2_11 v2_9 v2_10 v2_12 v2_13 v2_5 v2_7 v2_1 v2_3 v2_6
    have pub4 : Published m a s4.mem.read8 ws next k := by rw [b4];exact pub2
    have restEq : (prior m a).toList.drop (j+1) = xs := by rw [← List.drop_drop,tail];rfl
    have len : xs.length < 2^64 := by simp only [List.length_cons] at fit;omega
    obtain ⟨s5,h5,p5,b5,regs⟩ := ih restEq len pub4 h4 v4_0 v4_2 v4_4 v4_11 v4_9 v4_10 v4_12 v4_13 v4_5 v4_7 v4_1 v4_3 v4_6
    exact ⟨s5,h5,p1.join (p2.join (p4.join (p5))),b5,regs⟩
  | @take j w xs sum res log eq ok rest ih =>
    obtain ⟨s1,h1,p1,b1,v1_0,v1_2,v1_4,v1_11,v1_9,v1_10,v1_12,v1_13,v1_5,v1_7,v1_1,v1_3,v1_6⟩ := runPT (j:=j) (idx:=idx) ha he pub small fit h g0 g2 g4 g11 g9 g10 g12 g13 g5 g7 g1 g3 g6
    have pub1 : Published m a s1.mem.read8 ws next k := by rw [b1];exact pub
    rw [ite_eq_right (show (w::xs).length ≠ 0 by simp)] at h1
    have row : (prior m a)[j]? = some w := by
      have q := congrArg (fun x : List Withdrawal => x[0]?) tail
      simpa only [List.getElem?_drop,Nat.add_zero,Array.getElem?_toList,List.getElem?_cons_zero] using q
    obtain ⟨s2,h2,p2,b2,v2_0,v2_2,v2_4,v2_11,v2_9,v2_10,v2_12,v2_13,v2_5,v2_7,v2_1,v2_3,v2_6⟩ := runPK (n:=xs.length) ha he pub1 small row h1 v1_0 v1_2 v1_4 v1_11 v1_9 v1_10 v1_12 v1_13 v1_5 v1_7 v1_1 v1_3 v1_6
    have pub2 : Published m a s2.mem.read8 ws next k := by rw [b2];exact pub1
    rw [ite_eq_right (fun h => h eq)] at h2
    obtain ⟨s3,h3,p3,b3,v3_0,v3_2,v3_4,v3_11,v3_9,v3_10,v3_12,v3_13,v3_5,v3_7,v3_1,v3_3,v3_6⟩ := runPA ha he pub2 small row h2 v2_0 v2_2 v2_4 v2_11 v2_9 v2_10 v2_12 v2_13 v2_5 v2_7 v2_1 v2_3 v2_6
    have pub3 : Published m a s3.mem.read8 ws next k := by rw [b3];exact pub2
    rw [ite_eq_right (Nat.not_le.mpr ok)] at h3
    have sumEq : (sum+w.amount).toNat = sum.toNat+w.amount.toNat := by rw [UInt64.toNat_add,Nat.mod_eq_of_lt ok]
    rw [← sumEq] at v3_1
    obtain ⟨s4,h4,p4,b4,v4_0,v4_2,v4_4,v4_11,v4_9,v4_10,v4_12,v4_13,v4_5,v4_7,v4_1,v4_3,v4_6⟩ := runPN ha he pub3 small h3 v3_0 v3_2 v3_4 v3_11 v3_9 v3_10 v3_12 v3_13 v3_5 v3_7 v3_1 v3_3 v3_6
    have pub4 : Published m a s4.mem.read8 ws next k := by rw [b4];exact pub3
    have restEq : (prior m a).toList.drop (j+1) = xs := by rw [← List.drop_drop,tail];rfl
    have len : xs.length < 2^64 := by simp only [List.length_cons] at fit;omega
    obtain ⟨s5,h5,p5,b5,regs⟩ := ih restEq len pub4 h4 v4_0 v4_2 v4_4 v4_11 v4_9 v4_10 v4_12 v4_13 v4_5 v4_7 v4_1 v4_3 v4_6
    exact ⟨s5,h5,p1.join (p2.join (p3.join (p4.join (p5)))),b5,regs⟩
  | @fail j w xs sum eq bad =>
    obtain ⟨s1,h1,p1,b1,v1_0,v1_2,v1_4,v1_11,v1_9,v1_10,v1_12,v1_13,v1_5,v1_7,v1_1,v1_3,v1_6⟩ := runPT (j:=j) (idx:=idx) ha he pub small fit h g0 g2 g4 g11 g9 g10 g12 g13 g5 g7 g1 g3 g6
    have pub1 : Published m a s1.mem.read8 ws next k := by rw [b1];exact pub
    rw [ite_eq_right (show (w::xs).length ≠ 0 by simp)] at h1
    have row : (prior m a)[j]? = some w := by
      have q := congrArg (fun x : List Withdrawal => x[0]?) tail
      simpa only [List.getElem?_drop,Nat.add_zero,Array.getElem?_toList,List.getElem?_cons_zero] using q
    obtain ⟨s2,h2,p2,b2,v2_0,v2_2,v2_4,v2_11,v2_9,v2_10,v2_12,v2_13,v2_5,v2_7,v2_1,v2_3,v2_6⟩ := runPK (n:=xs.length) ha he pub1 small row h1 v1_0 v1_2 v1_4 v1_11 v1_9 v1_10 v1_12 v1_13 v1_5 v1_7 v1_1 v1_3 v1_6
    have pub2 : Published m a s2.mem.read8 ws next k := by rw [b2];exact pub1
    rw [ite_eq_right (fun h => h eq)] at h2
    obtain ⟨s3,h3,p3,b3,v3_0,v3_2,v3_4,v3_11,v3_9,v3_10,v3_12,v3_13,v3_5,v3_7,v3_1,v3_3,v3_6⟩ := runPA ha he pub2 small row h2 v2_0 v2_2 v2_4 v2_11 v2_9 v2_10 v2_12 v2_13 v2_5 v2_7 v2_1 v2_3 v2_6
    have pub3 : Published m a s3.mem.read8 ws next k := by rw [b3];exact pub2
    rw [ite_eq_left bad] at h3
    exact ⟨s3,h3,p1.join (p2.join (p3)),pub3,by simp⟩

theorem scanW (ha : admitted e m a) (he : Entry m a)
    (scan : Scan false idx j xs sum res path)
    (tail : ws.toList.drop j = xs)
    (fit : xs.length < 2^64)
    (pub : Published m a s.mem.read8 ws next k) (small : ws.size ≤ limit a)
    (h : Ready e 53 s)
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
    (g6 : get s 6 = addr (xs.length)) :
    ∃ t, Ready e (if res.isSome then 64 else 173) t ∧
      Segment e s t (eventsLog e a (path)) ∧
      Published m a t.mem.read8 ws next k ∧
      (∀ v0, res = some v0 →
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
      get t 1 = addr (v0.toNat)) := by
  induction scan generalizing s with
  | stop =>
    obtain ⟨s1,h1,p1,b1,v1_0,v1_2,v1_4,v1_11,v1_9,v1_10,v1_12,v1_13,v1_5,v1_7,v1_1,v1_3,v1_6⟩ := runWT ha he pub small fit h g0 g2 g4 g11 g9 g10 g12 g13 g5 g7 g1 g3 g6
    have pub1 : Published m a s1.mem.read8 ws next k := by rw [b1];exact pub
    rw [ite_eq_left (show ([] : List Withdrawal).length = 0 from rfl)] at h1
    refine ⟨s1,h1,p1,pub1,?_⟩
    intro v0 eq
    cases eq
    exact ⟨v1_0,v1_2,v1_4,v1_11,v1_9,v1_10,v1_12,v1_13,v1_5,v1_7,v1_1⟩
  | @skip j w xs sum res log ne rest ih =>
    obtain ⟨s1,h1,p1,b1,v1_0,v1_2,v1_4,v1_11,v1_9,v1_10,v1_12,v1_13,v1_5,v1_7,v1_1,v1_3,v1_6⟩ := runWT (j:=j) (idx:=idx) ha he pub small fit h g0 g2 g4 g11 g9 g10 g12 g13 g5 g7 g1 g3 g6
    have pub1 : Published m a s1.mem.read8 ws next k := by rw [b1];exact pub
    rw [ite_eq_right (show (w::xs).length ≠ 0 by simp)] at h1
    have row : ws[j]? = some w := by
      have q := congrArg (fun x : List Withdrawal => x[0]?) tail
      simpa only [List.getElem?_drop,Nat.add_zero,Array.getElem?_toList,List.getElem?_cons_zero] using q
    obtain ⟨s2,h2,p2,b2,v2_0,v2_2,v2_4,v2_11,v2_9,v2_10,v2_12,v2_13,v2_5,v2_7,v2_1,v2_3,v2_6⟩ := runWK (n:=xs.length) ha he pub1 small row h1 v1_0 v1_2 v1_4 v1_11 v1_9 v1_10 v1_12 v1_13 v1_5 v1_7 v1_1 v1_3 v1_6
    have pub2 : Published m a s2.mem.read8 ws next k := by rw [b2];exact pub1
    rw [ite_eq_left ne] at h2
    obtain ⟨s4,h4,p4,b4,v4_0,v4_2,v4_4,v4_11,v4_9,v4_10,v4_12,v4_13,v4_5,v4_7,v4_1,v4_3,v4_6⟩ := runWN ha he pub2 small h2 v2_0 v2_2 v2_4 v2_11 v2_9 v2_10 v2_12 v2_13 v2_5 v2_7 v2_1 v2_3 v2_6
    have pub4 : Published m a s4.mem.read8 ws next k := by rw [b4];exact pub2
    have restEq : ws.toList.drop (j+1) = xs := by rw [← List.drop_drop,tail];rfl
    have len : xs.length < 2^64 := by simp only [List.length_cons] at fit;omega
    obtain ⟨s5,h5,p5,b5,regs⟩ := ih restEq len pub4 h4 v4_0 v4_2 v4_4 v4_11 v4_9 v4_10 v4_12 v4_13 v4_5 v4_7 v4_1 v4_3 v4_6
    exact ⟨s5,h5,p1.join (p2.join (p4.join (p5))),b5,regs⟩
  | @take j w xs sum res log eq ok rest ih =>
    obtain ⟨s1,h1,p1,b1,v1_0,v1_2,v1_4,v1_11,v1_9,v1_10,v1_12,v1_13,v1_5,v1_7,v1_1,v1_3,v1_6⟩ := runWT (j:=j) (idx:=idx) ha he pub small fit h g0 g2 g4 g11 g9 g10 g12 g13 g5 g7 g1 g3 g6
    have pub1 : Published m a s1.mem.read8 ws next k := by rw [b1];exact pub
    rw [ite_eq_right (show (w::xs).length ≠ 0 by simp)] at h1
    have row : ws[j]? = some w := by
      have q := congrArg (fun x : List Withdrawal => x[0]?) tail
      simpa only [List.getElem?_drop,Nat.add_zero,Array.getElem?_toList,List.getElem?_cons_zero] using q
    obtain ⟨s2,h2,p2,b2,v2_0,v2_2,v2_4,v2_11,v2_9,v2_10,v2_12,v2_13,v2_5,v2_7,v2_1,v2_3,v2_6⟩ := runWK (n:=xs.length) ha he pub1 small row h1 v1_0 v1_2 v1_4 v1_11 v1_9 v1_10 v1_12 v1_13 v1_5 v1_7 v1_1 v1_3 v1_6
    have pub2 : Published m a s2.mem.read8 ws next k := by rw [b2];exact pub1
    rw [ite_eq_right (fun h => h eq)] at h2
    obtain ⟨s3,h3,p3,b3,v3_0,v3_2,v3_4,v3_11,v3_9,v3_10,v3_12,v3_13,v3_5,v3_7,v3_1,v3_3,v3_6⟩ := runWA ha he pub2 small row h2 v2_0 v2_2 v2_4 v2_11 v2_9 v2_10 v2_12 v2_13 v2_5 v2_7 v2_1 v2_3 v2_6
    have pub3 : Published m a s3.mem.read8 ws next k := by rw [b3];exact pub2
    rw [ite_eq_right (Nat.not_le.mpr ok)] at h3
    have sumEq : (sum+w.amount).toNat = sum.toNat+w.amount.toNat := by rw [UInt64.toNat_add,Nat.mod_eq_of_lt ok]
    rw [← sumEq] at v3_1
    obtain ⟨s4,h4,p4,b4,v4_0,v4_2,v4_4,v4_11,v4_9,v4_10,v4_12,v4_13,v4_5,v4_7,v4_1,v4_3,v4_6⟩ := runWN ha he pub3 small h3 v3_0 v3_2 v3_4 v3_11 v3_9 v3_10 v3_12 v3_13 v3_5 v3_7 v3_1 v3_3 v3_6
    have pub4 : Published m a s4.mem.read8 ws next k := by rw [b4];exact pub3
    have restEq : ws.toList.drop (j+1) = xs := by rw [← List.drop_drop,tail];rfl
    have len : xs.length < 2^64 := by simp only [List.length_cons] at fit;omega
    obtain ⟨s5,h5,p5,b5,regs⟩ := ih restEq len pub4 h4 v4_0 v4_2 v4_4 v4_11 v4_9 v4_10 v4_12 v4_13 v4_5 v4_7 v4_1 v4_3 v4_6
    exact ⟨s5,h5,p1.join (p2.join (p3.join (p4.join (p5)))),b5,regs⟩
  | @fail j w xs sum eq bad =>
    obtain ⟨s1,h1,p1,b1,v1_0,v1_2,v1_4,v1_11,v1_9,v1_10,v1_12,v1_13,v1_5,v1_7,v1_1,v1_3,v1_6⟩ := runWT (j:=j) (idx:=idx) ha he pub small fit h g0 g2 g4 g11 g9 g10 g12 g13 g5 g7 g1 g3 g6
    have pub1 : Published m a s1.mem.read8 ws next k := by rw [b1];exact pub
    rw [ite_eq_right (show (w::xs).length ≠ 0 by simp)] at h1
    have row : ws[j]? = some w := by
      have q := congrArg (fun x : List Withdrawal => x[0]?) tail
      simpa only [List.getElem?_drop,Nat.add_zero,Array.getElem?_toList,List.getElem?_cons_zero] using q
    obtain ⟨s2,h2,p2,b2,v2_0,v2_2,v2_4,v2_11,v2_9,v2_10,v2_12,v2_13,v2_5,v2_7,v2_1,v2_3,v2_6⟩ := runWK (n:=xs.length) ha he pub1 small row h1 v1_0 v1_2 v1_4 v1_11 v1_9 v1_10 v1_12 v1_13 v1_5 v1_7 v1_1 v1_3 v1_6
    have pub2 : Published m a s2.mem.read8 ws next k := by rw [b2];exact pub1
    rw [ite_eq_right (fun h => h eq)] at h2
    obtain ⟨s3,h3,p3,b3,v3_0,v3_2,v3_4,v3_11,v3_9,v3_10,v3_12,v3_13,v3_5,v3_7,v3_1,v3_3,v3_6⟩ := runWA ha he pub2 small row h2 v2_0 v2_2 v2_4 v2_11 v2_9 v2_10 v2_12 v2_13 v2_5 v2_7 v2_1 v2_3 v2_6
    have pub3 : Published m a s3.mem.read8 ws next k := by rw [b3];exact pub2
    rw [ite_eq_left bad] at h3
    exact ⟨s3,h3,p1.join (p2.join (p3)),pub3,by simp⟩

end Lantern.Proofs.ARM64.GetValidatorsSweepWithdrawals
