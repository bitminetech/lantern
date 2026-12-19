import LanternProofs.RISCV64.GetValidatorsSweepWithdrawals.Issue
import LanternProofs.ValidatorSweepAmounts
import LanternProofs.GetValidatorsSweepWithdrawals
import LanternProofs.RISCV64.GetValidatorsSweepWithdrawals.Threshold

noncomputable section
namespace Lantern.Proofs.RISCV64.GetValidatorsSweepWithdrawals

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.GetValidatorsSweepWithdrawals
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.GetValidatorsSweepWithdrawals

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Mode}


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
    (pub : Published m a s.mem ws next k) (small : ws.size ≤ limit a)
    (h : Ready e a.mode 228 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g12 : s.reg 12 = addr (a.prior))
    (g14 : s.reg 14 = addr (a.out))
    (g28 : s.reg 28 = addr (a.used))
    (g31 : s.reg 31 = addr (limit a))
    (g6 : s.reg 6 = addr (field a))
    (g7 : s.reg 7 = addr (a.validators))
    (g29 : s.reg 29 = addr (maximum a))
    (g30 : s.reg 30 = addr (epoch a))
    (g15 : s.reg 15 = addr (idx))
    (g17 : s.reg 17 = addr ((named idx).toNat))
    (g11 : s.reg 11 = addr (sum.toNat)) :
    ∃ v t, Ready e a.mode (if choice.isSome then 584 else 644) v t ∧
      Segment e u s v t (eventsLog e a (path)) ∧
      Lantern.Proofs.GetValidatorsSweepWithdrawals.Frame m a t.mem ∧
      Held e t ∧
      (∀ z, choice = some z → Published m a t.mem z.1 z.2 k ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 12 = addr (a.prior) ∧
      t.reg 14 = addr (a.out) ∧
      t.reg 28 = addr (a.used) ∧
      t.reg 31 = addr (limit a) ∧
      t.reg 6 = addr (field a) ∧
      t.reg 7 = addr (a.validators) ∧
      t.reg 29 = addr (maximum a) ∧
      t.reg 30 = addr (epoch a) ∧
      t.reg 15 = addr (idx)) := by
  cases select with
  | under bad =>
    obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_12,v1_14,v1_28,v1_31,v1_6,v1_7,v1_29,v1_30,v1_15,v1_17,v1_11,v1_5⟩ := runBalance ha he pub small hi h keep g10 g12 g14 g28 g31 g6 g7 g29 g30 g15 g17 g11
    have pub1 : Published m a s1.mem ws next k := by rw [b1];exact pub
    rw [ite_eq_left bad] at h1
    exact ⟨u1,s1,h1,p1,frame pub1 small,k1,by simp⟩
  | reject safe no =>
    obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_12,v1_14,v1_28,v1_31,v1_6,v1_7,v1_29,v1_30,v1_15,v1_17,v1_11,v1_13⟩ := credentialsPath ha he safe hi pub small h keep g10 g12 g14 g28 g31 g6 g7 g29 g30 g15 g17 g11
    rw [ite_eq_right no] at h1
    exact ⟨u1,s1,h1,p1,frame b1 small,k1,by intro z hz;cases hz;exact ⟨b1,v1_10,v1_12,v1_14,v1_28,v1_31,v1_6,v1_7,v1_29,v1_30,v1_15⟩⟩
  | empty safe yes now zero =>
    obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_12,v1_14,v1_28,v1_31,v1_6,v1_7,v1_29,v1_30,v1_15,v1_17,v1_11,v1_13⟩ := credentialsPath ha he safe hi pub small h keep g10 g12 g14 g28 g31 g6 g7 g29 g30 g15 g17 g11
    rw [ite_eq_left yes] at h1
    obtain ⟨u2,s2,h2,p2,b2,k2,v2_10,v2_12,v2_14,v2_28,v2_31,v2_6,v2_7,v2_29,v2_30,v2_15,v2_17,v2_11,v2_13⟩ := runDue (amount:=net m a idx sum) ha he b1 small hi h1 k1 v1_10 v1_12 v1_14 v1_28 v1_31 v1_6 v1_7 v1_29 v1_30 v1_15 v1_17 v1_11 v1_13
    have pub2 : Published m a s2.mem ws next k := by rw [b2];exact b1
    rw [ite_eq_right (Nat.not_lt.mpr now)] at h2
    obtain ⟨u3,s3,h3,p3,b3,k3,v3_10,v3_12,v3_14,v3_28,v3_31,v3_6,v3_7,v3_29,v3_30,v3_15,v3_17,v3_11,v3_13⟩ := runPositive (amount:=net m a idx sum) ha he pub2 small h2 k2 v2_10 v2_12 v2_14 v2_28 v2_31 v2_6 v2_7 v2_29 v2_30 v2_15 v2_17 v2_11 v2_13
    have pub3 : Published m a s3.mem ws next k := by rw [b3];exact pub2
    rw [ite_eq_left zero] at h3
    exact ⟨u3,s3,h3,(by rw [appLog];exact p1.join (p2.join (p3))),frame pub3 small,k3,by intro z hz;cases hz;exact ⟨pub3,v3_10,v3_12,v3_14,v3_28,v3_31,v3_6,v3_7,v3_29,v3_30,v3_15⟩⟩
  | full safe yes now pos send =>
    obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_12,v1_14,v1_28,v1_31,v1_6,v1_7,v1_29,v1_30,v1_15,v1_17,v1_11,v1_13⟩ := credentialsPath ha he safe hi pub small h keep g10 g12 g14 g28 g31 g6 g7 g29 g30 g15 g17 g11
    rw [ite_eq_left yes] at h1
    obtain ⟨u2,s2,h2,p2,b2,k2,v2_10,v2_12,v2_14,v2_28,v2_31,v2_6,v2_7,v2_29,v2_30,v2_15,v2_17,v2_11,v2_13⟩ := runDue (amount:=net m a idx sum) ha he b1 small hi h1 k1 v1_10 v1_12 v1_14 v1_28 v1_31 v1_6 v1_7 v1_29 v1_30 v1_15 v1_17 v1_11 v1_13
    have pub2 : Published m a s2.mem ws next k := by rw [b2];exact b1
    rw [ite_eq_right (Nat.not_lt.mpr now)] at h2
    obtain ⟨u3,s3,h3,p3,b3,k3,v3_10,v3_12,v3_14,v3_28,v3_31,v3_6,v3_7,v3_29,v3_30,v3_15,v3_17,v3_11,v3_13⟩ := runPositive (amount:=net m a idx sum) ha he pub2 small h2 k2 v2_10 v2_12 v2_14 v2_28 v2_31 v2_6 v2_7 v2_29 v2_30 v2_15 v2_17 v2_11 v2_13
    have pub3 : Published m a s3.mem ws next k := by rw [b3];exact pub2
    rw [ite_eq_right pos] at h3
    obtain ⟨u4,s4,h4,p4,b4,k4,v4_10,v4_12,v4_14,v4_28,v4_31,v4_6,v4_7,v4_29,v4_30,v4_15,v4_17,v4_11,v4_13⟩ := runDirect (amount:=net m a idx sum) ha he pub3 small h3 k3 v3_10 v3_12 v3_14 v3_28 v3_31 v3_6 v3_7 v3_29 v3_30 v3_15 v3_17 v3_11 v3_13
    have pub4 : Published m a s4.mem ws next k := by rw [b4];exact pub3
    obtain ⟨u6,s6,h6,p6,b6,k6,final⟩ := issuePayment ha he send hi space pub4 small h4 k4 v4_10 v4_12 v4_14 v4_28 v4_31 v4_6 v4_7 v4_29 v4_30 v4_15 v4_17 v4_11 v4_13
    exact ⟨u6,s6,h6,(by simp only [List.append_assoc,List.cons_append,List.nil_append];rw [appLog];exact p1.join (p2.join (p3.join (p4.join (p6))))),b6,k6,final⟩
  | different safe yes early off =>
    obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_12,v1_14,v1_28,v1_31,v1_6,v1_7,v1_29,v1_30,v1_15,v1_17,v1_11,v1_13,v1_16⟩ := capPath ha he safe hi yes early pub small h keep g10 g12 g14 g28 g31 g6 g7 g29 g30 g15 g17 g11
    rw [ite_eq_left off] at h1
    exact ⟨u1,s1,h1,p1,frame b1 small,k1,by intro z hz;cases hz;exact ⟨b1,v1_10,v1_12,v1_14,v1_28,v1_31,v1_6,v1_7,v1_29,v1_30,v1_15⟩⟩
  | low safe yes early eq low =>
    obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_12,v1_14,v1_28,v1_31,v1_6,v1_7,v1_29,v1_30,v1_15,v1_17,v1_11,v1_13,v1_16⟩ := capPath ha he safe hi yes early pub small h keep g10 g12 g14 g28 g31 g6 g7 g29 g30 g15 g17 g11
    rw [ite_eq_right (fun h => h eq)] at h1
    obtain ⟨u2,s2,h2,p2,b2,k2,v2_10,v2_12,v2_14,v2_28,v2_31,v2_6,v2_7,v2_29,v2_30,v2_15,v2_17,v2_11,v2_13,v2_16⟩ := runExcess (amount:=net m a idx sum) ha he b1 small h1 k1 v1_10 v1_12 v1_14 v1_28 v1_31 v1_6 v1_7 v1_29 v1_30 v1_15 v1_17 v1_11 v1_13 v1_16
    have pub2 : Published m a s2.mem ws next k := by rw [b2];exact b1
    rw [ite_eq_left low] at h2
    exact ⟨u2,s2,h2,(by rw [appLog];exact p1.join (p2)),frame pub2 small,k2,by intro z hz;cases hz;exact ⟨pub2,v2_10,v2_12,v2_14,v2_28,v2_31,v2_6,v2_7,v2_29,v2_30,v2_15⟩⟩
  | extra safe yes early eq more send =>
    obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_12,v1_14,v1_28,v1_31,v1_6,v1_7,v1_29,v1_30,v1_15,v1_17,v1_11,v1_13,v1_16⟩ := capPath ha he safe hi yes early pub small h keep g10 g12 g14 g28 g31 g6 g7 g29 g30 g15 g17 g11
    rw [ite_eq_right (fun h => h eq)] at h1
    obtain ⟨u2,s2,h2,p2,b2,k2,v2_10,v2_12,v2_14,v2_28,v2_31,v2_6,v2_7,v2_29,v2_30,v2_15,v2_17,v2_11,v2_13,v2_16⟩ := runExcess (amount:=net m a idx sum) ha he b1 small h1 k1 v1_10 v1_12 v1_14 v1_28 v1_31 v1_6 v1_7 v1_29 v1_30 v1_15 v1_17 v1_11 v1_13 v1_16
    have pub2 : Published m a s2.mem ws next k := by rw [b2];exact b1
    rw [ite_eq_right (Nat.not_le.mpr more)] at h2
    obtain ⟨u3,s3,h3,p3,b3,k3,v3_10,v3_12,v3_14,v3_28,v3_31,v3_6,v3_7,v3_29,v3_30,v3_15,v3_17,v3_11,v3_13⟩ := runReduce (amount:=net m a idx sum) ha he pub2 small more h2 k2 v2_10 v2_12 v2_14 v2_28 v2_31 v2_6 v2_7 v2_29 v2_30 v2_15 v2_17 v2_11 v2_13 v2_16
    have pub3 : Published m a s3.mem ws next k := by rw [b3];exact pub2
    obtain ⟨u6,s6,h6,p6,b6,k6,final⟩ := issuePayment ha he send hi space pub3 small h3 k3 v3_10 v3_12 v3_14 v3_28 v3_31 v3_6 v3_7 v3_29 v3_30 v3_15 v3_17 v3_11 v3_13
    exact ⟨u6,s6,h6,(by simp only [List.append_assoc,List.cons_append,List.nil_append];rw [appLog];exact p1.join (p2.join (p3.join (p6)))),b6,k6,final⟩

theorem visit (ha : admitted e m a) (he : Entry m a)
    (turn : Turn m a idx ws next choice path) (hi : idx < a.validators)
    (space : ws.size < limit a)
    (pub : Published m a s.mem ws next k) (small : ws.size ≤ limit a)
    (h : Ready e a.mode 148 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g12 : s.reg 12 = addr (a.prior))
    (g14 : s.reg 14 = addr (a.out))
    (g28 : s.reg 28 = addr (a.used))
    (g31 : s.reg 31 = addr (limit a))
    (g6 : s.reg 6 = addr (field a))
    (g7 : s.reg 7 = addr (a.validators))
    (g29 : s.reg 29 = addr (maximum a))
    (g30 : s.reg 30 = addr (epoch a))
    (g15 : s.reg 15 = addr (idx))
    (g17 : s.reg 17 = addr ((named idx).toNat))
    (g11 : s.reg 11 = addr (0))
    (g13 : s.reg 13 = addr (a.prior))
    (g16 : s.reg 16 = addr (a.used)) :
    ∃ v t, Ready e a.mode (if choice.isSome then 584 else 644) v t ∧
      Segment e u s v t (eventsLog e a (path)) ∧
      Lantern.Proofs.GetValidatorsSweepWithdrawals.Frame m a t.mem ∧
      Held e t ∧
      (∀ z, choice = some z → Published m a t.mem z.1 z.2 k ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 12 = addr (a.prior) ∧
      t.reg 14 = addr (a.out) ∧
      t.reg 28 = addr (a.used) ∧
      t.reg 31 = addr (limit a) ∧
      t.reg 6 = addr (field a) ∧
      t.reg 7 = addr (a.validators) ∧
      t.reg 29 = addr (maximum a) ∧
      t.reg 30 = addr (epoch a) ∧
      t.reg 15 = addr (idx)) := by
  cases turn with
  | fail total =>
    obtain ⟨u1,s1,h1,p1,b1,k1,regs⟩ := sumAll ha he total pub small h keep g10 g12 g14 g28 g31 g6 g7 g29 g30 g15 g17 g11 g13 g16
    exact ⟨u1,s1,h1,p1,frame b1 small,k1,by simp⟩
  | ok total select =>
    obtain ⟨u1,s1,h1,p1,b1,k1,regs⟩ := sumAll ha he total pub small h keep g10 g12 g14 g28 g31 g6 g7 g29 g30 g15 g17 g11 g13 g16
    obtain ⟨v1_10,v1_12,v1_14,v1_28,v1_31,v1_6,v1_7,v1_29,v1_30,v1_15,v1_17,v1_11⟩ := regs _ rfl
    obtain ⟨u2,s2,h2,p2,b2,k2,final⟩ := pick ha he select hi space b1 small h1 k1 v1_10 v1_12 v1_14 v1_28 v1_31 v1_6 v1_7 v1_29 v1_30 v1_15 v1_17 v1_11
    exact ⟨u2,s2,h2,(by rw [appLog];exact p1.join p2),b2,k2,final⟩

end Lantern.Proofs.RISCV64.GetValidatorsSweepWithdrawals
