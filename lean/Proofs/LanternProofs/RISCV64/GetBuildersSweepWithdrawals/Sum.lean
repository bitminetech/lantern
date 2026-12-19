import LanternProofs.BuilderSweepArithmetic
import LanternProofs.GetBuildersSweepWithdrawals
import LanternProofs.RISCV64.GetBuildersSweepWithdrawals.Scans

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

theorem sumAll (ha : admitted e m a) (he : Entry m a)
    (total : Total m a idx ws res path)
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
  have len : (prior m a).toList.length = a.used := by rw [Array.length_toList,priorSize]
  have count : (prior m a).toList.length < 2^64 := by rw [len];exact he.usedLt
  rw [← len] at g16
  cases total with
  | failed first =>
    obtain ⟨u1,s1,h1,p1,b1,k1,regs⟩ := scanP ha he first rfl count pub small h keep g10 g12 g14 g28 g31 g6 g7 g29 g30 g15 g17 g11 g13 g16
    exact ⟨u1,s1,h1,p1,b1,k1,by simp⟩
  | both first second =>
    obtain ⟨u1,s1,h1,p1,b1,k1,regs⟩ := scanP ha he first rfl count pub small h keep g10 g12 g14 g28 g31 g6 g7 g29 g30 g15 g17 g11 g13 g16
    obtain ⟨v1_10,v1_12,v1_14,v1_28,v1_31,v1_6,v1_7,v1_29,v1_30,v1_15,v1_17,v1_11⟩ := regs _ rfl
    obtain ⟨u2,s2,h2,p2,b2,k2,v2_10,v2_12,v2_14,v2_28,v2_31,v2_6,v2_7,v2_29,v2_30,v2_15,v2_17,v2_11,v2_13,v2_16⟩ := runSwitch ha he b1 small h1 k1 v1_10 v1_12 v1_14 v1_28 v1_31 v1_6 v1_7 v1_29 v1_30 v1_15 v1_17 v1_11
    have pub2 : Published m a s2.mem ws next k := by rw [b2];exact b1
    have size : ws.toList.length < 2^64 := by rw [Array.length_toList];exact pub.count.1
    rw [← Array.length_toList] at v2_16
    obtain ⟨u3,s3,h3,p3,b3,k3,final⟩ := scanW ha he second rfl size pub2 small h2 k2 v2_10 v2_12 v2_14 v2_28 v2_31 v2_6 v2_7 v2_29 v2_30 v2_15 v2_17 v2_11 v2_13 v2_16
    exact ⟨u3,s3,h3,(by rw [appLog];exact p1.join (p2.join p3)),b3,k3,final⟩

end Lantern.Proofs.RISCV64.GetBuildersSweepWithdrawals
