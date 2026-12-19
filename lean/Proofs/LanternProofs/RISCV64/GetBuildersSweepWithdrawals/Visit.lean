import LanternProofs.RISCV64.GetBuildersSweepWithdrawals.Sum
import LanternProofs.GetBuildersSweepWithdrawals
import LanternProofs.RISCV64.GetBuildersSweepWithdrawals.Append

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

variable {choice : Choice}

theorem pick (ha : admitted e m a) (he : Entry m a)
    (select : Select m a idx ws next sum choice path) (hi : idx < a.builders)
    (space : ws.size < limit a)
    (pub : Published m a s.mem ws next k) (small : ws.size ≤ limit a)
    (h : Ready e a.preset 220 u s)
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
    (g11 : s.reg 11 = addr (sum.toNat)) :
    ∃ v t, Ready e a.preset (if choice.isSome then 496 else 556) v t ∧
      Segment e u s v t (eventsLog e a (path)) ∧
      Lantern.Proofs.GetBuildersSweepWithdrawals.Frame m a t.mem ∧
      Held e t ∧
      (∀ z, choice = some z → Published m a t.mem z.1 z.2 k ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 12 = addr (a.prior) ∧
      t.reg 14 = addr (a.out) ∧
      t.reg 28 = addr (a.used) ∧
      t.reg 31 = addr (limit a) ∧
      t.reg 6 = addr (field a) ∧
      t.reg 7 = addr (a.builders) ∧
      t.reg 29 = addr (maximum a) ∧
      t.reg 30 = addr (epoch a) ∧
      t.reg 15 = addr (idx)) := by
  obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_12,v1_14,v1_28,v1_31,v1_6,v1_7,v1_29,v1_30,v1_15,v1_17,v1_11,v1_13⟩ := runDue ha he pub small hi h keep g10 g12 g14 g28 g31 g6 g7 g29 g30 g15 g17 g11
  have pub1 : Published m a s1.mem ws next k := by rw [b1];exact pub
  cases select with
  | later early =>
    rw [ite_eq_left early] at h1
    exact ⟨u1,s1,h1,p1,frame pub1 small,k1,by intro z hz;cases hz;exact ⟨pub1,v1_10,v1_12,v1_14,v1_28,v1_31,v1_6,v1_7,v1_29,v1_30,v1_15⟩⟩
  | empty now low =>
    rw [ite_eq_right (Nat.not_lt.mpr now)] at h1
    obtain ⟨u2,s2,h2,p2,b2,k2,v2_10,v2_12,v2_14,v2_28,v2_31,v2_6,v2_7,v2_29,v2_30,v2_15,v2_17,v2_11,v2_13,v2_5⟩ := runBalance ha he pub1 small hi h1 k1 v1_10 v1_12 v1_14 v1_28 v1_31 v1_6 v1_7 v1_29 v1_30 v1_15 v1_17 v1_11 v1_13
    have pub2 : Published m a s2.mem ws next k := by rw [b2];exact pub1
    rw [ite_eq_left low] at h2
    exact ⟨u2,s2,h2,p1.join (p2),frame pub2 small,k2,by intro z hz;cases hz;exact ⟨pub2,v2_10,v2_12,v2_14,v2_28,v2_31,v2_6,v2_7,v2_29,v2_30,v2_15⟩⟩
  | fail now pos last =>
    rw [ite_eq_right (Nat.not_lt.mpr now)] at h1
    obtain ⟨u2,s2,h2,p2,b2,k2,v2_10,v2_12,v2_14,v2_28,v2_31,v2_6,v2_7,v2_29,v2_30,v2_15,v2_17,v2_11,v2_13,v2_5⟩ := runBalance ha he pub1 small hi h1 k1 v1_10 v1_12 v1_14 v1_28 v1_31 v1_6 v1_7 v1_29 v1_30 v1_15 v1_17 v1_11 v1_13
    have pub2 : Published m a s2.mem ws next k := by rw [b2];exact pub1
    rw [ite_eq_right (Nat.not_le.mpr pos)] at h2
    obtain ⟨u3,s3,h3,p3,b3,k3,v3_10,v3_12,v3_14,v3_28,v3_31,v3_6,v3_7,v3_29,v3_30,v3_15,v3_17,v3_11,v3_13,v3_16,v3_5⟩ := runCheck ha he pub2 small pos h2 k2 v2_10 v2_12 v2_14 v2_28 v2_31 v2_6 v2_7 v2_29 v2_30 v2_15 v2_17 v2_11 v2_13 v2_5
    have pub3 : Published m a s3.mem ws next k := by rw [b3];exact pub2
    rw [ite_eq_left last] at h3
    exact ⟨u3,s3,h3,p1.join (p2.join (p3)),frame pub3 small,k3,by simp⟩
  | make now pos fit =>
    rw [ite_eq_right (Nat.not_lt.mpr now)] at h1
    obtain ⟨u2,s2,h2,p2,b2,k2,v2_10,v2_12,v2_14,v2_28,v2_31,v2_6,v2_7,v2_29,v2_30,v2_15,v2_17,v2_11,v2_13,v2_5⟩ := runBalance ha he pub1 small hi h1 k1 v1_10 v1_12 v1_14 v1_28 v1_31 v1_6 v1_7 v1_29 v1_30 v1_15 v1_17 v1_11 v1_13
    have pub2 : Published m a s2.mem ws next k := by rw [b2];exact pub1
    rw [ite_eq_right (Nat.not_le.mpr pos)] at h2
    obtain ⟨u3,s3,h3,p3,b3,k3,v3_10,v3_12,v3_14,v3_28,v3_31,v3_6,v3_7,v3_29,v3_30,v3_15,v3_17,v3_11,v3_13,v3_16,v3_5⟩ := runCheck ha he pub2 small pos h2 k2 v2_10 v2_12 v2_14 v2_28 v2_31 v2_6 v2_7 v2_29 v2_30 v2_15 v2_17 v2_11 v2_13 v2_5
    have pub3 : Published m a s3.mem ws next k := by rw [b3];exact pub2
    rw [ite_eq_right (show next.toNat ≠ 2^64-1 by omega)] at h3
    obtain ⟨u4,s4,h4,p4,b4,k4,v4_10,v4_12,v4_14,v4_28,v4_31,v4_6,v4_7,v4_29,v4_30,v4_15⟩ := appendRow ha he hi space fit pub3 h3 k3 v3_10 v3_12 v3_14 v3_28 v3_31 v3_6 v3_7 v3_29 v3_30 v3_15 v3_17 v3_11 v3_13 v3_16 v3_5
    exact ⟨u4,s4,h4,p1.join (p2.join (p3.join (p4))),frame b4 (by rw [Array.size_push];omega),k4,by intro z hz;cases hz;exact ⟨b4,v4_10,v4_12,v4_14,v4_28,v4_31,v4_6,v4_7,v4_29,v4_30,v4_15⟩⟩

theorem visit (ha : admitted e m a) (he : Entry m a)
    (turn : Turn m a idx ws next choice path) (hi : idx < a.builders)
    (space : ws.size < limit a)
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
    (g11 : s.reg 11 = addr (0))
    (g13 : s.reg 13 = addr (a.prior))
    (g16 : s.reg 16 = addr (a.used)) :
    ∃ v t, Ready e a.preset (if choice.isSome then 496 else 556) v t ∧
      Segment e u s v t (eventsLog e a (path)) ∧
      Lantern.Proofs.GetBuildersSweepWithdrawals.Frame m a t.mem ∧
      Held e t ∧
      (∀ z, choice = some z → Published m a t.mem z.1 z.2 k ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 12 = addr (a.prior) ∧
      t.reg 14 = addr (a.out) ∧
      t.reg 28 = addr (a.used) ∧
      t.reg 31 = addr (limit a) ∧
      t.reg 6 = addr (field a) ∧
      t.reg 7 = addr (a.builders) ∧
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

end Lantern.Proofs.RISCV64.GetBuildersSweepWithdrawals
