import LanternProofs.ValidatorSweepAmounts
import LanternProofs.GetValidatorsSweepWithdrawals
import LanternProofs.RISCV64.GetValidatorsSweepWithdrawals.Credentials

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

theorem capPath (ha : admitted e m a) (he : Entry m a)
    (safe : sum.toNat ≤ balance m a idx) (hi : idx < a.validators)
    (yes : accepts m a idx) (early : epoch a < due m a idx)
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
    ∃ v t, Ready e a.mode (if effective m a idx ≠ ceilingAt m a idx then 584 else 344) v t ∧
      Segment e u s v t (eventsLog e a (threshold m a idx)) ∧
      Published m a t.mem ws next k ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 12 = addr (a.prior) ∧
      t.reg 14 = addr (a.out) ∧
      t.reg 28 = addr (a.used) ∧
      t.reg 31 = addr (limit a) ∧
      t.reg 6 = addr (field a) ∧
      t.reg 7 = addr (a.validators) ∧
      t.reg 29 = addr (maximum a) ∧
      t.reg 30 = addr (epoch a) ∧
      t.reg 15 = addr (idx) ∧
      t.reg 17 = addr ((named idx).toNat) ∧
      t.reg 11 = addr ((net m a idx sum).toNat) ∧
      t.reg 13 = addr (source a idx) ∧
      t.reg 16 = addr (ceilingAt m a idx) := by
  obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_12,v1_14,v1_28,v1_31,v1_6,v1_7,v1_29,v1_30,v1_15,v1_17,v1_11,v1_13⟩ := credentialsPath ha he safe hi pub small h keep g10 g12 g14 g28 g31 g6 g7 g29 g30 g15 g17 g11
  rw [ite_eq_left yes] at h1
  obtain ⟨u2,s2,h2,p2,b2,k2,v2_10,v2_12,v2_14,v2_28,v2_31,v2_6,v2_7,v2_29,v2_30,v2_15,v2_17,v2_11,v2_13⟩ := runDue (amount:=net m a idx sum) ha he b1 small hi h1 k1 v1_10 v1_12 v1_14 v1_28 v1_31 v1_6 v1_7 v1_29 v1_30 v1_15 v1_17 v1_11 v1_13
  have pub2 : Published m a s2.mem ws next k := by rw [b2];exact b1
  rw [ite_eq_left early] at h2
  obtain ⟨u3,s3,h3,p3,b3,k3,v3_10,v3_12,v3_14,v3_28,v3_31,v3_6,v3_7,v3_29,v3_30,v3_15,v3_17,v3_11,v3_13,v3_16⟩ := runCap (amount:=net m a idx sum) ha he pub2 small hi h2 k2 v2_10 v2_12 v2_14 v2_28 v2_31 v2_6 v2_7 v2_29 v2_30 v2_15 v2_17 v2_11 v2_13
  have pub3 : Published m a s3.mem ws next k := by rw [b3];exact pub2
  unfold threshold
  by_cases flag : prefixByte m a idx = 1
  · rw [ite_eq_left flag] at h3
    have size : ceilingAt m a idx = 32000000000 := by simp [ceilingAt,flag]
    rw [← size] at v3_16
    obtain ⟨u5,s5,h5,p5,b5,k5,v5_10,v5_12,v5_14,v5_28,v5_31,v5_6,v5_7,v5_29,v5_30,v5_15,v5_17,v5_11,v5_13,v5_16⟩ := runEffectiveTest (amount:=net m a idx sum) ha he pub3 small hi h3 k3 v3_10 v3_12 v3_14 v3_28 v3_31 v3_6 v3_7 v3_29 v3_30 v3_15 v3_17 v3_11 v3_13 v3_16
    have pub5 : Published m a s5.mem ws next k := by rw [b5];exact pub3
    simp only [ite_eq_left flag,List.append_assoc,List.nil_append,List.cons_append]
    exact ⟨u5,s5,h5,(by rw [appLog];exact p1.join (p2.join (p3.join (p5)))),pub5,k5,v5_10,v5_12,v5_14,v5_28,v5_31,v5_6,v5_7,v5_29,v5_30,v5_15,v5_17,v5_11,v5_13,v5_16⟩
  · rw [ite_eq_right flag] at h3
    obtain ⟨u4,s4,h4,p4,b4,k4,v4_10,v4_12,v4_14,v4_28,v4_31,v4_6,v4_7,v4_29,v4_30,v4_15,v4_17,v4_11,v4_13,v4_16⟩ := runGrow (amount:=net m a idx sum) ha he pub3 small h3 k3 v3_10 v3_12 v3_14 v3_28 v3_31 v3_6 v3_7 v3_29 v3_30 v3_15 v3_17 v3_11 v3_13 v3_16
    have pub4 : Published m a s4.mem ws next k := by rw [b4];exact pub3
    have size : ceilingAt m a idx = 2048000000000 := by
      unfold accepts at yes
      unfold lastPrefix at yes
      unfold ceilingAt
      split at yes <;> rename_i h
      · rw [ite_eq_left ⟨h,yes.resolve_left flag⟩]
      · exact (flag (yes.resolve_left flag)).elim
    rw [← size] at v4_16
    obtain ⟨u5,s5,h5,p5,b5,k5,v5_10,v5_12,v5_14,v5_28,v5_31,v5_6,v5_7,v5_29,v5_30,v5_15,v5_17,v5_11,v5_13,v5_16⟩ := runEffectiveTest (amount:=net m a idx sum) ha he pub4 small hi h4 k4 v4_10 v4_12 v4_14 v4_28 v4_31 v4_6 v4_7 v4_29 v4_30 v4_15 v4_17 v4_11 v4_13 v4_16
    have pub5 : Published m a s5.mem ws next k := by rw [b5];exact pub4
    simp only [ite_eq_right flag,List.append_assoc,List.nil_append,List.cons_append]
    exact ⟨u5,s5,h5,(by rw [appLog];exact p1.join (p2.join (p3.join (p4.join (p5))))),pub5,k5,v5_10,v5_12,v5_14,v5_28,v5_31,v5_6,v5_7,v5_29,v5_30,v5_15,v5_17,v5_11,v5_13,v5_16⟩

end Lantern.Proofs.RISCV64.GetValidatorsSweepWithdrawals
