import LanternProofs.ValidatorSweepAmounts
import LanternProofs.GetValidatorsSweepWithdrawals
import LanternProofs.RISCV64.GetValidatorsSweepWithdrawals.Loop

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

theorem route (ha : admitted e m a) (he : Entry m a) {last : EndAt} (sched : Schedule m a last path)
    (h : Ready e a.mode 0 u s) (orig : s.mem = m)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (a.number))
    (g12 : s.reg 12 = addr (a.prior))
    (g13 : s.reg 13 = addr (a.scratch))
    (g14 : s.reg 14 = addr (a.out)) :
    ∃ v t, Ready e a.mode (returnAt last) v t ∧
      Segment e u s v t (eventsLog e a (path)) ∧
      Lantern.Proofs.GetValidatorsSweepWithdrawals.Frame m a t.mem ∧
      Held e t ∧
      Result m a (t.reg 10).toNat t.mem := by
  obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_11,v1_12,v1_14⟩ := runScratch ha he h orig keep g10 g11 g12 g13 g14
  cases sched with
  | short low =>
    rw [ite_eq_left low] at h1
    obtain ⟨u9,s9,h9,p9,b9,k9,v9_10⟩ := runShort ha h1 k1
    have same := b9.trans b1
    refine ⟨u9,s9,h9,p1.join (p9),fun q _ => congrFun same q,k9,⟨?_,fun _ hs => Lantern.Reference.GetValidatorsSweepWithdrawals.agreement he hs⟩⟩
    rw [v9_10,ite_eq_right (Nat.not_le.mpr low)]
    exact ⟨rfl,same⟩
  | invalid enough bad =>
    rw [ite_eq_right (Nat.not_lt.mpr enough)] at h1
    obtain ⟨u2,s2,h2,p2,b2,k2,v2_10,v2_11,v2_12,v2_14,v2_28,v2_31⟩ := runLimit ha he h1 b1 k1 v1_10 v1_11 v1_12 v1_14
    have pos : 0 < limit a := by unfold limit maxCount;cases a.preset <;> decide
    rw [ite_eq_left (show limit a-1 < a.used by omega)] at h2
    obtain ⟨u9,s9,h9,p9,b9,k9,v9_10⟩ := runInvalid ha h2 k2
    have same := b9.trans b2
    refine ⟨u9,s9,h9,p1.join (p2.join (p9)),fun q _ => congrFun same q,k9,⟨?_,fun _ hs => Lantern.Reference.GetValidatorsSweepWithdrawals.agreement he hs⟩⟩
    rw [v9_10,ite_eq_left enough,expected,ite_eq_right (Nat.not_lt.mpr bad)]
    exact ⟨rfl,same⟩
  | run enough valid main =>
    rw [ite_eq_right (Nat.not_lt.mpr enough)] at h1
    obtain ⟨u2,s2,h2,p2,b2,k2,v2_10,v2_11,v2_12,v2_14,v2_28,v2_31⟩ := runLimit ha he h1 b1 k1 v1_10 v1_11 v1_12 v1_14
    rw [ite_eq_right (show ¬limit a-1 < a.used by omega)] at h2
    obtain ⟨u3,s3,h3,p3,b3,k3,v3_10,v3_12,v3_14,v3_28,v3_31⟩ := runInit ha he h2 b2 k2 v2_10 v2_11 v2_12 v2_14 v2_28 v2_31
    have small : (#[] : Array Withdrawal).size ≤ limit a := by simp
    obtain ⟨u4,s4,h4,p4,b4,k4,v4_10,v4_12,v4_14,v4_28,v4_31,v4_6,v4_7,v4_29,v4_30,v4_15⟩ := runPrep ha he b3 small h3 k3 v3_10 v3_12 v3_14 v3_28 v3_31
    have pub4 : Published m a s4.mem #[] (UInt64.ofNat a.first) 0 := by rw [b4];exact b3
    obtain ⟨u5,s5,h5,p5,b5,k5,proof⟩ := traverse ha he (Nat.le_of_lt valid) main (Nat.zero_add _) he.startLt pub4 small h4 k4 v4_10 v4_12 v4_14 v4_28 v4_31 v4_6 v4_7 v4_29 v4_30 v4_15
    refine ⟨u5,s5,h5,p1.join (p2.join (p3.join (p4.join (p5)))),b5,k5,⟨?_,fun _ hs => Lantern.Reference.GetValidatorsSweepWithdrawals.agreement he hs⟩⟩
    rw [ite_eq_left enough,expected,ite_eq_left valid]
    apply postNormal
    rw [main.value]
    exact proof

end Lantern.Proofs.RISCV64.GetValidatorsSweepWithdrawals
