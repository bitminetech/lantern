import LanternProofs.BuilderSweepArithmetic
import LanternProofs.GetBuildersSweepWithdrawals
import LanternProofs.RISCV64.GetBuildersSweepWithdrawals.Logs

noncomputable section
namespace Lantern.Proofs.RISCV64.GetBuildersSweepWithdrawals

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.GetBuildersSweepWithdrawals
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.GetBuildersSweepWithdrawals

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


variable {idx : Nat}


open Lantern.Reference.GetBuilderWithdrawals (listBytes maxCount)
open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero)
open Lantern.Reference.GetIndexForNewBuilder (buildersOffset u64At_lt)
open EthLib.Consensus (Withdrawal)
variable {ws : Array Withdrawal} {next : UInt64} {sum : UInt64} {j : Nat}


open Lantern.Reference.GetBuilderWithdrawals (Answer)
variable {path : Tape} {ans : Answer} {pos : Nat} {batch : Batch}

variable {res : Option UInt64} {xs : List Withdrawal}

theorem scanP (ha : admitted e m a) (he : Entry m a)
    (scan : Scan true idx j xs sum res path)
    (tail : (prior m a).toList.drop j = xs)
    (fit : xs.length < 2^64)
    (pub : Published m a s.mem ws next k) (small : ws.size ≤ limit a)
    (h : Ready e a.preset 140 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g12 : s.reg 12 = addr (a.prior))
    (g14 : s.reg 14 = addr (a.out))
    (g28 : s.reg 28 = addr (a.used))
    (g31 : s.reg 31 = addr (limit a))
    (g6 : s.reg 6 = addr (field a))
    (g7 : s.reg 7 = addr (a.builders))
    (g29 : s.reg 29 = addr (maximum a))
    (g30 : s.reg 30 = addr (epoch a))
    (g15 : s.reg 15 = addr (idx))
    (g17 : s.reg 17 = addr ((named idx).toNat))
    (g11 : s.reg 11 = addr (sum.toNat))
    (g13 : s.reg 13 = addr (cursor a j))
    (g16 : s.reg 16 = addr (xs.length)) :
    ∃ v t, Ready e a.preset (if res.isSome then 176 else 556) v t ∧
      Segment e u s v t (eventsLog e a (path)) ∧
      Published m a t.mem ws next k ∧
      Held e t ∧
      (∀ v0, res = some v0 →
      t.reg 10 = addr (a.state) ∧
      t.reg 12 = addr (a.prior) ∧
      t.reg 14 = addr (a.out) ∧
      t.reg 28 = addr (a.used) ∧
      t.reg 31 = addr (limit a) ∧
      t.reg 6 = addr (field a) ∧
      t.reg 7 = addr (a.builders) ∧
      t.reg 29 = addr (maximum a) ∧
      t.reg 30 = addr (epoch a) ∧
      t.reg 15 = addr (idx) ∧
      t.reg 17 = addr ((named idx).toNat) ∧
      t.reg 11 = addr (v0.toNat)) := by
  induction scan generalizing u s with
  | stop =>
    obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_12,v1_14,v1_28,v1_31,v1_6,v1_7,v1_29,v1_30,v1_15,v1_17,v1_11,v1_13,v1_16⟩ := runPT ha he pub small fit h keep g10 g12 g14 g28 g31 g6 g7 g29 g30 g15 g17 g11 g13 g16
    have pub1 : Published m a s1.mem ws next k := by rw [b1];exact pub
    rw [ite_eq_left (show ([] : List Withdrawal).length = 0 from rfl)] at h1
    refine ⟨u1,s1,h1,p1,pub1,k1,?_⟩
    intro v0 eq
    cases eq
    exact ⟨v1_10,v1_12,v1_14,v1_28,v1_31,v1_6,v1_7,v1_29,v1_30,v1_15,v1_17,v1_11⟩
  | @skip j w xs sum res log ne rest ih =>
    obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_12,v1_14,v1_28,v1_31,v1_6,v1_7,v1_29,v1_30,v1_15,v1_17,v1_11,v1_13,v1_16⟩ := runPT (j:=j) (idx:=idx) ha he pub small fit h keep g10 g12 g14 g28 g31 g6 g7 g29 g30 g15 g17 g11 g13 g16
    have pub1 : Published m a s1.mem ws next k := by rw [b1];exact pub
    rw [ite_eq_right (show (w::xs).length ≠ 0 by simp)] at h1
    have row : (prior m a)[j]? = some w := by
      have q := congrArg (fun x : List Withdrawal => x[0]?) tail
      simpa only [List.getElem?_drop,Nat.add_zero,Array.getElem?_toList,List.getElem?_cons_zero] using q
    obtain ⟨u2,s2,h2,p2,b2,k2,v2_10,v2_12,v2_14,v2_28,v2_31,v2_6,v2_7,v2_29,v2_30,v2_15,v2_17,v2_11,v2_13,v2_16⟩ := runPK (n:=xs.length) ha he pub1 small row h1 k1 v1_10 v1_12 v1_14 v1_28 v1_31 v1_6 v1_7 v1_29 v1_30 v1_15 v1_17 v1_11 v1_13 v1_16
    have pub2 : Published m a s2.mem ws next k := by rw [b2];exact pub1
    rw [ite_eq_left ne] at h2
    obtain ⟨u4,s4,h4,p4,b4,k4,v4_10,v4_12,v4_14,v4_28,v4_31,v4_6,v4_7,v4_29,v4_30,v4_15,v4_17,v4_11,v4_13,v4_16⟩ := runPN ha he pub2 small h2 k2 v2_10 v2_12 v2_14 v2_28 v2_31 v2_6 v2_7 v2_29 v2_30 v2_15 v2_17 v2_11 v2_13 v2_16
    have pub4 : Published m a s4.mem ws next k := by rw [b4];exact pub2
    have restEq : (prior m a).toList.drop (j+1) = xs := by rw [← List.drop_drop,tail];rfl
    have len : xs.length < 2^64 := by simp only [List.length_cons] at fit;omega
    obtain ⟨u5,s5,h5,p5,b5,k5,regs⟩ := ih restEq len pub4 h4 k4 v4_10 v4_12 v4_14 v4_28 v4_31 v4_6 v4_7 v4_29 v4_30 v4_15 v4_17 v4_11 v4_13 v4_16
    exact ⟨u5,s5,h5,p1.join (p2.join (p4.join (p5))),b5,k5,regs⟩
  | @take j w xs sum res log eq ok rest ih =>
    obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_12,v1_14,v1_28,v1_31,v1_6,v1_7,v1_29,v1_30,v1_15,v1_17,v1_11,v1_13,v1_16⟩ := runPT (j:=j) (idx:=idx) ha he pub small fit h keep g10 g12 g14 g28 g31 g6 g7 g29 g30 g15 g17 g11 g13 g16
    have pub1 : Published m a s1.mem ws next k := by rw [b1];exact pub
    rw [ite_eq_right (show (w::xs).length ≠ 0 by simp)] at h1
    have row : (prior m a)[j]? = some w := by
      have q := congrArg (fun x : List Withdrawal => x[0]?) tail
      simpa only [List.getElem?_drop,Nat.add_zero,Array.getElem?_toList,List.getElem?_cons_zero] using q
    obtain ⟨u2,s2,h2,p2,b2,k2,v2_10,v2_12,v2_14,v2_28,v2_31,v2_6,v2_7,v2_29,v2_30,v2_15,v2_17,v2_11,v2_13,v2_16⟩ := runPK (n:=xs.length) ha he pub1 small row h1 k1 v1_10 v1_12 v1_14 v1_28 v1_31 v1_6 v1_7 v1_29 v1_30 v1_15 v1_17 v1_11 v1_13 v1_16
    have pub2 : Published m a s2.mem ws next k := by rw [b2];exact pub1
    rw [ite_eq_right (fun h => h eq)] at h2
    obtain ⟨u3,s3,h3,p3,b3,k3,v3_10,v3_12,v3_14,v3_28,v3_31,v3_6,v3_7,v3_29,v3_30,v3_15,v3_17,v3_11,v3_13,v3_16⟩ := runPA ha he pub2 small row h2 k2 v2_10 v2_12 v2_14 v2_28 v2_31 v2_6 v2_7 v2_29 v2_30 v2_15 v2_17 v2_11 v2_13 v2_16
    have pub3 : Published m a s3.mem ws next k := by rw [b3];exact pub2
    rw [ite_eq_right (Nat.not_le.mpr ok)] at h3
    have sumEq : (sum+w.amount).toNat = sum.toNat+w.amount.toNat := by rw [UInt64.toNat_add,Nat.mod_eq_of_lt ok]
    rw [← sumEq] at v3_11
    obtain ⟨u4,s4,h4,p4,b4,k4,v4_10,v4_12,v4_14,v4_28,v4_31,v4_6,v4_7,v4_29,v4_30,v4_15,v4_17,v4_11,v4_13,v4_16⟩ := runPN ha he pub3 small h3 k3 v3_10 v3_12 v3_14 v3_28 v3_31 v3_6 v3_7 v3_29 v3_30 v3_15 v3_17 v3_11 v3_13 v3_16
    have pub4 : Published m a s4.mem ws next k := by rw [b4];exact pub3
    have restEq : (prior m a).toList.drop (j+1) = xs := by rw [← List.drop_drop,tail];rfl
    have len : xs.length < 2^64 := by simp only [List.length_cons] at fit;omega
    obtain ⟨u5,s5,h5,p5,b5,k5,regs⟩ := ih restEq len pub4 h4 k4 v4_10 v4_12 v4_14 v4_28 v4_31 v4_6 v4_7 v4_29 v4_30 v4_15 v4_17 v4_11 v4_13 v4_16
    exact ⟨u5,s5,h5,p1.join (p2.join (p3.join (p4.join (p5)))),b5,k5,regs⟩
  | @fail j w xs sum eq bad =>
    obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_12,v1_14,v1_28,v1_31,v1_6,v1_7,v1_29,v1_30,v1_15,v1_17,v1_11,v1_13,v1_16⟩ := runPT (j:=j) (idx:=idx) ha he pub small fit h keep g10 g12 g14 g28 g31 g6 g7 g29 g30 g15 g17 g11 g13 g16
    have pub1 : Published m a s1.mem ws next k := by rw [b1];exact pub
    rw [ite_eq_right (show (w::xs).length ≠ 0 by simp)] at h1
    have row : (prior m a)[j]? = some w := by
      have q := congrArg (fun x : List Withdrawal => x[0]?) tail
      simpa only [List.getElem?_drop,Nat.add_zero,Array.getElem?_toList,List.getElem?_cons_zero] using q
    obtain ⟨u2,s2,h2,p2,b2,k2,v2_10,v2_12,v2_14,v2_28,v2_31,v2_6,v2_7,v2_29,v2_30,v2_15,v2_17,v2_11,v2_13,v2_16⟩ := runPK (n:=xs.length) ha he pub1 small row h1 k1 v1_10 v1_12 v1_14 v1_28 v1_31 v1_6 v1_7 v1_29 v1_30 v1_15 v1_17 v1_11 v1_13 v1_16
    have pub2 : Published m a s2.mem ws next k := by rw [b2];exact pub1
    rw [ite_eq_right (fun h => h eq)] at h2
    obtain ⟨u3,s3,h3,p3,b3,k3,v3_10,v3_12,v3_14,v3_28,v3_31,v3_6,v3_7,v3_29,v3_30,v3_15,v3_17,v3_11,v3_13,v3_16⟩ := runPA ha he pub2 small row h2 k2 v2_10 v2_12 v2_14 v2_28 v2_31 v2_6 v2_7 v2_29 v2_30 v2_15 v2_17 v2_11 v2_13 v2_16
    have pub3 : Published m a s3.mem ws next k := by rw [b3];exact pub2
    rw [ite_eq_left bad] at h3
    exact ⟨u3,s3,h3,p1.join (p2.join (p3)),pub3,k3,by simp⟩

theorem scanW (ha : admitted e m a) (he : Entry m a)
    (scan : Scan false idx j xs sum res path)
    (tail : ws.toList.drop j = xs)
    (fit : xs.length < 2^64)
    (pub : Published m a s.mem ws next k) (small : ws.size ≤ limit a)
    (h : Ready e a.preset 184 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g12 : s.reg 12 = addr (a.prior))
    (g14 : s.reg 14 = addr (a.out))
    (g28 : s.reg 28 = addr (a.used))
    (g31 : s.reg 31 = addr (limit a))
    (g6 : s.reg 6 = addr (field a))
    (g7 : s.reg 7 = addr (a.builders))
    (g29 : s.reg 29 = addr (maximum a))
    (g30 : s.reg 30 = addr (epoch a))
    (g15 : s.reg 15 = addr (idx))
    (g17 : s.reg 17 = addr ((named idx).toNat))
    (g11 : s.reg 11 = addr (sum.toNat))
    (g13 : s.reg 13 = addr (dest a j))
    (g16 : s.reg 16 = addr (xs.length)) :
    ∃ v t, Ready e a.preset (if res.isSome then 220 else 556) v t ∧
      Segment e u s v t (eventsLog e a (path)) ∧
      Published m a t.mem ws next k ∧
      Held e t ∧
      (∀ v0, res = some v0 →
      t.reg 10 = addr (a.state) ∧
      t.reg 12 = addr (a.prior) ∧
      t.reg 14 = addr (a.out) ∧
      t.reg 28 = addr (a.used) ∧
      t.reg 31 = addr (limit a) ∧
      t.reg 6 = addr (field a) ∧
      t.reg 7 = addr (a.builders) ∧
      t.reg 29 = addr (maximum a) ∧
      t.reg 30 = addr (epoch a) ∧
      t.reg 15 = addr (idx) ∧
      t.reg 17 = addr ((named idx).toNat) ∧
      t.reg 11 = addr (v0.toNat)) := by
  induction scan generalizing u s with
  | stop =>
    obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_12,v1_14,v1_28,v1_31,v1_6,v1_7,v1_29,v1_30,v1_15,v1_17,v1_11,v1_13,v1_16⟩ := runWT ha he pub small fit h keep g10 g12 g14 g28 g31 g6 g7 g29 g30 g15 g17 g11 g13 g16
    have pub1 : Published m a s1.mem ws next k := by rw [b1];exact pub
    rw [ite_eq_left (show ([] : List Withdrawal).length = 0 from rfl)] at h1
    refine ⟨u1,s1,h1,p1,pub1,k1,?_⟩
    intro v0 eq
    cases eq
    exact ⟨v1_10,v1_12,v1_14,v1_28,v1_31,v1_6,v1_7,v1_29,v1_30,v1_15,v1_17,v1_11⟩
  | @skip j w xs sum res log ne rest ih =>
    obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_12,v1_14,v1_28,v1_31,v1_6,v1_7,v1_29,v1_30,v1_15,v1_17,v1_11,v1_13,v1_16⟩ := runWT (j:=j) (idx:=idx) ha he pub small fit h keep g10 g12 g14 g28 g31 g6 g7 g29 g30 g15 g17 g11 g13 g16
    have pub1 : Published m a s1.mem ws next k := by rw [b1];exact pub
    rw [ite_eq_right (show (w::xs).length ≠ 0 by simp)] at h1
    have row : ws[j]? = some w := by
      have q := congrArg (fun x : List Withdrawal => x[0]?) tail
      simpa only [List.getElem?_drop,Nat.add_zero,Array.getElem?_toList,List.getElem?_cons_zero] using q
    obtain ⟨u2,s2,h2,p2,b2,k2,v2_10,v2_12,v2_14,v2_28,v2_31,v2_6,v2_7,v2_29,v2_30,v2_15,v2_17,v2_11,v2_13,v2_16⟩ := runWK (n:=xs.length) ha he pub1 small row h1 k1 v1_10 v1_12 v1_14 v1_28 v1_31 v1_6 v1_7 v1_29 v1_30 v1_15 v1_17 v1_11 v1_13 v1_16
    have pub2 : Published m a s2.mem ws next k := by rw [b2];exact pub1
    rw [ite_eq_left ne] at h2
    obtain ⟨u4,s4,h4,p4,b4,k4,v4_10,v4_12,v4_14,v4_28,v4_31,v4_6,v4_7,v4_29,v4_30,v4_15,v4_17,v4_11,v4_13,v4_16⟩ := runWN ha he pub2 small h2 k2 v2_10 v2_12 v2_14 v2_28 v2_31 v2_6 v2_7 v2_29 v2_30 v2_15 v2_17 v2_11 v2_13 v2_16
    have pub4 : Published m a s4.mem ws next k := by rw [b4];exact pub2
    have restEq : ws.toList.drop (j+1) = xs := by rw [← List.drop_drop,tail];rfl
    have len : xs.length < 2^64 := by simp only [List.length_cons] at fit;omega
    obtain ⟨u5,s5,h5,p5,b5,k5,regs⟩ := ih restEq len pub4 h4 k4 v4_10 v4_12 v4_14 v4_28 v4_31 v4_6 v4_7 v4_29 v4_30 v4_15 v4_17 v4_11 v4_13 v4_16
    exact ⟨u5,s5,h5,p1.join (p2.join (p4.join (p5))),b5,k5,regs⟩
  | @take j w xs sum res log eq ok rest ih =>
    obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_12,v1_14,v1_28,v1_31,v1_6,v1_7,v1_29,v1_30,v1_15,v1_17,v1_11,v1_13,v1_16⟩ := runWT (j:=j) (idx:=idx) ha he pub small fit h keep g10 g12 g14 g28 g31 g6 g7 g29 g30 g15 g17 g11 g13 g16
    have pub1 : Published m a s1.mem ws next k := by rw [b1];exact pub
    rw [ite_eq_right (show (w::xs).length ≠ 0 by simp)] at h1
    have row : ws[j]? = some w := by
      have q := congrArg (fun x : List Withdrawal => x[0]?) tail
      simpa only [List.getElem?_drop,Nat.add_zero,Array.getElem?_toList,List.getElem?_cons_zero] using q
    obtain ⟨u2,s2,h2,p2,b2,k2,v2_10,v2_12,v2_14,v2_28,v2_31,v2_6,v2_7,v2_29,v2_30,v2_15,v2_17,v2_11,v2_13,v2_16⟩ := runWK (n:=xs.length) ha he pub1 small row h1 k1 v1_10 v1_12 v1_14 v1_28 v1_31 v1_6 v1_7 v1_29 v1_30 v1_15 v1_17 v1_11 v1_13 v1_16
    have pub2 : Published m a s2.mem ws next k := by rw [b2];exact pub1
    rw [ite_eq_right (fun h => h eq)] at h2
    obtain ⟨u3,s3,h3,p3,b3,k3,v3_10,v3_12,v3_14,v3_28,v3_31,v3_6,v3_7,v3_29,v3_30,v3_15,v3_17,v3_11,v3_13,v3_16⟩ := runWA ha he pub2 small row h2 k2 v2_10 v2_12 v2_14 v2_28 v2_31 v2_6 v2_7 v2_29 v2_30 v2_15 v2_17 v2_11 v2_13 v2_16
    have pub3 : Published m a s3.mem ws next k := by rw [b3];exact pub2
    rw [ite_eq_right (Nat.not_le.mpr ok)] at h3
    have sumEq : (sum+w.amount).toNat = sum.toNat+w.amount.toNat := by rw [UInt64.toNat_add,Nat.mod_eq_of_lt ok]
    rw [← sumEq] at v3_11
    obtain ⟨u4,s4,h4,p4,b4,k4,v4_10,v4_12,v4_14,v4_28,v4_31,v4_6,v4_7,v4_29,v4_30,v4_15,v4_17,v4_11,v4_13,v4_16⟩ := runWN ha he pub3 small h3 k3 v3_10 v3_12 v3_14 v3_28 v3_31 v3_6 v3_7 v3_29 v3_30 v3_15 v3_17 v3_11 v3_13 v3_16
    have pub4 : Published m a s4.mem ws next k := by rw [b4];exact pub3
    have restEq : ws.toList.drop (j+1) = xs := by rw [← List.drop_drop,tail];rfl
    have len : xs.length < 2^64 := by simp only [List.length_cons] at fit;omega
    obtain ⟨u5,s5,h5,p5,b5,k5,regs⟩ := ih restEq len pub4 h4 k4 v4_10 v4_12 v4_14 v4_28 v4_31 v4_6 v4_7 v4_29 v4_30 v4_15 v4_17 v4_11 v4_13 v4_16
    exact ⟨u5,s5,h5,p1.join (p2.join (p3.join (p4.join (p5)))),b5,k5,regs⟩
  | @fail j w xs sum eq bad =>
    obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_12,v1_14,v1_28,v1_31,v1_6,v1_7,v1_29,v1_30,v1_15,v1_17,v1_11,v1_13,v1_16⟩ := runWT (j:=j) (idx:=idx) ha he pub small fit h keep g10 g12 g14 g28 g31 g6 g7 g29 g30 g15 g17 g11 g13 g16
    have pub1 : Published m a s1.mem ws next k := by rw [b1];exact pub
    rw [ite_eq_right (show (w::xs).length ≠ 0 by simp)] at h1
    have row : ws[j]? = some w := by
      have q := congrArg (fun x : List Withdrawal => x[0]?) tail
      simpa only [List.getElem?_drop,Nat.add_zero,Array.getElem?_toList,List.getElem?_cons_zero] using q
    obtain ⟨u2,s2,h2,p2,b2,k2,v2_10,v2_12,v2_14,v2_28,v2_31,v2_6,v2_7,v2_29,v2_30,v2_15,v2_17,v2_11,v2_13,v2_16⟩ := runWK (n:=xs.length) ha he pub1 small row h1 k1 v1_10 v1_12 v1_14 v1_28 v1_31 v1_6 v1_7 v1_29 v1_30 v1_15 v1_17 v1_11 v1_13 v1_16
    have pub2 : Published m a s2.mem ws next k := by rw [b2];exact pub1
    rw [ite_eq_right (fun h => h eq)] at h2
    obtain ⟨u3,s3,h3,p3,b3,k3,v3_10,v3_12,v3_14,v3_28,v3_31,v3_6,v3_7,v3_29,v3_30,v3_15,v3_17,v3_11,v3_13,v3_16⟩ := runWA ha he pub2 small row h2 k2 v2_10 v2_12 v2_14 v2_28 v2_31 v2_6 v2_7 v2_29 v2_30 v2_15 v2_17 v2_11 v2_13 v2_16
    have pub3 : Published m a s3.mem ws next k := by rw [b3];exact pub2
    rw [ite_eq_left bad] at h3
    exact ⟨u3,s3,h3,p1.join (p2.join (p3)),pub3,k3,by simp⟩

end Lantern.Proofs.RISCV64.GetBuildersSweepWithdrawals
