import LanternProofs.ValidatorSweepAmounts
import LanternProofs.GetValidatorsSweepWithdrawals
import LanternProofs.RISCV64.GetValidatorsSweepWithdrawals.Visit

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

theorem advanceIndex (ha : admitted e m a) (he : Entry m a)
    (hi : idx < a.validators) (inc : k+1 < 2^64)
    (pub : Published m a s.mem ws next k) (small : ws.size ≤ limit a)
    (h : Ready e a.mode 584 u s)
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
    (g15 : s.reg 15 = addr (idx)) :
    ∃ v t, Ready e a.mode 104 v t ∧
      Segment e u s v t (eventsLog e a (advanceSteps a idx)) ∧
      Published m a t.mem ws next (k+1) ∧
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
      t.reg 15 = addr (advance idx a.validators) := by
  obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_12,v1_14,v1_28,v1_31,v1_6,v1_7,v1_29,v1_30,v1_15⟩ := runCycle ha he pub small hi h keep g10 g12 g14 g28 g31 g6 g7 g29 g30 g15
  have pub1 : Published m a s1.mem ws next k := by rw [b1];exact pub
  unfold advance advanceSteps
  by_cases ok : idx+1 < a.validators
  · rw [ite_eq_left ok] at h1
    simp only [ite_eq_left ok]
    obtain ⟨u3,s3,h3,p3,b3,k3,v3_10,v3_12,v3_14,v3_28,v3_31,v3_6,v3_7,v3_29,v3_30,v3_15⟩ := runIncrement ha he inc pub1 small h1 k1 v1_10 v1_12 v1_14 v1_28 v1_31 v1_6 v1_7 v1_29 v1_30 v1_15
    exact ⟨u3,s3,h3,p1.join (p3),b3,k3,v3_10,v3_12,v3_14,v3_28,v3_31,v3_6,v3_7,v3_29,v3_30,v3_15⟩
  · rw [ite_eq_right ok] at h1
    simp only [ite_eq_right ok]
    obtain ⟨u2,s2,h2,p2,b2,k2,v2_10,v2_12,v2_14,v2_28,v2_31,v2_6,v2_7,v2_29,v2_30,v2_15⟩ := runWrap ha he pub1 small h1 k1 v1_10 v1_12 v1_14 v1_28 v1_31 v1_6 v1_7 v1_29 v1_30
    have pub2 : Published m a s2.mem ws next k := by rw [b2];exact pub1
    obtain ⟨u3,s3,h3,p3,b3,k3,v3_10,v3_12,v3_14,v3_28,v3_31,v3_6,v3_7,v3_29,v3_30,v3_15⟩ := runIncrement ha he inc pub2 small h2 k2 v2_10 v2_12 v2_14 v2_28 v2_31 v2_6 v2_7 v2_29 v2_30 v2_15
    exact ⟨u3,s3,h3,p1.join (p2.join (p3)),b3,k3,v3_10,v3_12,v3_14,v3_28,v3_31,v3_6,v3_7,v3_29,v3_30,v3_15⟩

end Lantern.Proofs.RISCV64.GetValidatorsSweepWithdrawals
