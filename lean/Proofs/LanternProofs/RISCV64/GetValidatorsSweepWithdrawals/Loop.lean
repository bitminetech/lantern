import LanternProofs.ValidatorSweepAmounts
import LanternProofs.GetValidatorsSweepWithdrawals
import LanternProofs.RISCV64.GetValidatorsSweepWithdrawals.Advance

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

theorem traverse (ha : admitted e m a) (he : Entry m a)
    (valid : a.used ≤ limit a) (sweep : Sweep m a n ws next idx k ans path)
    (fuel : k+n = visits a) (hi0 : idx < 2^64)
    (pub : Published m a s.mem ws next k) (small : ws.size ≤ limit a)
    (h : Ready e a.mode 104 u s)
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
    ∃ v t, Ready e a.mode (returnAt (terminal ans)) v t ∧
      Segment e u s v t (eventsLog e a (path)) ∧
      Lantern.Proofs.GetValidatorsSweepWithdrawals.Frame m a t.mem ∧
      Held e t ∧
      Post m a (t.reg 10).toNat t.mem ans := by
  induction sweep generalizing u s with
  | @endMax ws next idx k end0 =>
    change k+0 = min a.validators (maximum a) at fuel
    obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_12,v1_14,v1_28,v1_31,v1_6,v1_7,v1_29,v1_30,v1_15,v1_5⟩ := runBound ha he pub small h keep g10 g12 g14 g28 g31 g6 g7 g29 g30 g15
    have pub1 : Published m a s1.mem ws next k := by rw [b1];exact pub
    rw [ite_eq_left end0] at h1
    obtain ⟨u9,s9,h9,p9,b9,k9,v9_10⟩ := runDone ha h1 k1
    exact ⟨u9,s9,h9,p1.join (p9),by rw [b9];exact frame pub1 small,k9,by rw [v9_10,b9];exact ⟨rfl,pub1⟩⟩
  | @endCount ws next idx k lt end0 =>
    change k+0 = min a.validators (maximum a) at fuel
    obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_12,v1_14,v1_28,v1_31,v1_6,v1_7,v1_29,v1_30,v1_15,v1_5⟩ := runBound ha he pub small h keep g10 g12 g14 g28 g31 g6 g7 g29 g30 g15
    have pub1 : Published m a s1.mem ws next k := by rw [b1];exact pub
    rw [ite_eq_right (by omega)] at h1
    obtain ⟨u2,s2,h2,p2,b2,k2,v2_10,v2_12,v2_14,v2_28,v2_31,v2_6,v2_7,v2_29,v2_30,v2_15⟩ := runCount ha he pub1 small h1 k1 v1_10 v1_12 v1_14 v1_28 v1_31 v1_6 v1_7 v1_29 v1_30 v1_15 v1_5
    have pub2 : Published m a s2.mem ws next k := by rw [b2];exact pub1
    rw [ite_eq_left end0] at h2
    obtain ⟨u9,s9,h9,p9,b9,k9,v9_10⟩ := runDone ha h2 k2
    exact ⟨u9,s9,h9,p1.join (p2.join (p9)),by rw [b9];exact frame pub2 small,k9,by rw [v9_10,b9];exact ⟨rfl,pub2⟩⟩
  | @full n ws next idx k stop =>
    change k+(n+1) = min a.validators (maximum a) at fuel
    obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_12,v1_14,v1_28,v1_31,v1_6,v1_7,v1_29,v1_30,v1_15,v1_5⟩ := runBound ha he pub small h keep g10 g12 g14 g28 g31 g6 g7 g29 g30 g15
    have pub1 : Published m a s1.mem ws next k := by rw [b1];exact pub
    rw [ite_eq_right (by omega)] at h1
    obtain ⟨u2,s2,h2,p2,b2,k2,v2_10,v2_12,v2_14,v2_28,v2_31,v2_6,v2_7,v2_29,v2_30,v2_15⟩ := runCount ha he pub1 small h1 k1 v1_10 v1_12 v1_14 v1_28 v1_31 v1_6 v1_7 v1_29 v1_30 v1_15 v1_5
    have pub2 : Published m a s2.mem ws next k := by rw [b2];exact pub1
    rw [ite_eq_right (by omega)] at h2
    obtain ⟨u3,s3,h3,p3,b3,k3,v3_10,v3_12,v3_14,v3_28,v3_31,v3_6,v3_7,v3_29,v3_30,v3_15⟩ := runFull ha he pub2 small valid h2 k2 v2_10 v2_12 v2_14 v2_28 v2_31 v2_6 v2_7 v2_29 v2_30 v2_15
    have pub3 : Published m a s3.mem ws next k := by rw [b3];exact pub2
    rw [ite_eq_left stop] at h3
    obtain ⟨u9,s9,h9,p9,b9,k9,v9_10⟩ := runDone ha h3 k3
    exact ⟨u9,s9,h9,p1.join (p2.join (p3.join (p9))),by rw [b9];exact frame pub3 small,k9,by rw [v9_10,b9];exact ⟨rfl,pub3⟩⟩
  | @bad n ws next idx k room bad =>
    change k+(n+1) = min a.validators (maximum a) at fuel
    obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_12,v1_14,v1_28,v1_31,v1_6,v1_7,v1_29,v1_30,v1_15,v1_5⟩ := runBound ha he pub small h keep g10 g12 g14 g28 g31 g6 g7 g29 g30 g15
    have pub1 : Published m a s1.mem ws next k := by rw [b1];exact pub
    rw [ite_eq_right (by omega)] at h1
    obtain ⟨u2,s2,h2,p2,b2,k2,v2_10,v2_12,v2_14,v2_28,v2_31,v2_6,v2_7,v2_29,v2_30,v2_15⟩ := runCount ha he pub1 small h1 k1 v1_10 v1_12 v1_14 v1_28 v1_31 v1_6 v1_7 v1_29 v1_30 v1_15 v1_5
    have pub2 : Published m a s2.mem ws next k := by rw [b2];exact pub1
    rw [ite_eq_right (by omega)] at h2
    obtain ⟨u3,s3,h3,p3,b3,k3,v3_10,v3_12,v3_14,v3_28,v3_31,v3_6,v3_7,v3_29,v3_30,v3_15⟩ := runFull ha he pub2 small valid h2 k2 v2_10 v2_12 v2_14 v2_28 v2_31 v2_6 v2_7 v2_29 v2_30 v2_15
    have pub3 : Published m a s3.mem ws next k := by rw [b3];exact pub2
    rw [ite_eq_right (Nat.not_le.mpr room)] at h3
    obtain ⟨u4,s4,h4,p4,b4,k4,v4_10,v4_12,v4_14,v4_28,v4_31,v4_6,v4_7,v4_29,v4_30,v4_15⟩ := runValid ha he pub3 small hi0 h3 k3 v3_10 v3_12 v3_14 v3_28 v3_31 v3_6 v3_7 v3_29 v3_30 v3_15
    have pub4 : Published m a s4.mem ws next k := by rw [b4];exact pub3
    rw [ite_eq_left bad] at h4
    obtain ⟨u9,s9,h9,p9,b9,k9,v9_10⟩ := runBad ha h4 k4
    exact ⟨u9,s9,h9,p1.join (p2.join (p3.join (p4.join (p9)))),by rw [b9];exact frame pub4 small,k9,by rw [v9_10];rfl⟩
  | @overflow n ws next idx k l room hi step =>
    change k+(n+1) = min a.validators (maximum a) at fuel
    obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_12,v1_14,v1_28,v1_31,v1_6,v1_7,v1_29,v1_30,v1_15,v1_5⟩ := runBound ha he pub small h keep g10 g12 g14 g28 g31 g6 g7 g29 g30 g15
    have pub1 : Published m a s1.mem ws next k := by rw [b1];exact pub
    rw [ite_eq_right (by omega)] at h1
    obtain ⟨u2,s2,h2,p2,b2,k2,v2_10,v2_12,v2_14,v2_28,v2_31,v2_6,v2_7,v2_29,v2_30,v2_15⟩ := runCount ha he pub1 small h1 k1 v1_10 v1_12 v1_14 v1_28 v1_31 v1_6 v1_7 v1_29 v1_30 v1_15 v1_5
    have pub2 : Published m a s2.mem ws next k := by rw [b2];exact pub1
    rw [ite_eq_right (by omega)] at h2
    obtain ⟨u3,s3,h3,p3,b3,k3,v3_10,v3_12,v3_14,v3_28,v3_31,v3_6,v3_7,v3_29,v3_30,v3_15⟩ := runFull ha he pub2 small valid h2 k2 v2_10 v2_12 v2_14 v2_28 v2_31 v2_6 v2_7 v2_29 v2_30 v2_15
    have pub3 : Published m a s3.mem ws next k := by rw [b3];exact pub2
    rw [ite_eq_right (Nat.not_le.mpr room)] at h3
    obtain ⟨u4,s4,h4,p4,b4,k4,v4_10,v4_12,v4_14,v4_28,v4_31,v4_6,v4_7,v4_29,v4_30,v4_15⟩ := runValid ha he pub3 small hi0 h3 k3 v3_10 v3_12 v3_14 v3_28 v3_31 v3_6 v3_7 v3_29 v3_30 v3_15
    have pub4 : Published m a s4.mem ws next k := by rw [b4];exact pub3
    rw [ite_eq_right (Nat.not_le.mpr hi)] at h4
    obtain ⟨u5,s5,h5,p5,b5,k5,v5_10,v5_12,v5_14,v5_28,v5_31,v5_6,v5_7,v5_29,v5_30,v5_15,v5_17,v5_11,v5_13,v5_16⟩ := runOpen ha he pub4 small hi h4 k4 v4_10 v4_12 v4_14 v4_28 v4_31 v4_6 v4_7 v4_29 v4_30 v4_15
    have pub5 : Published m a s5.mem ws next k := by rw [b5];exact pub4
    obtain ⟨u6,s6,h6,p6,b6,k6,info⟩ := visit ha he step hi (by omega) pub5 small h5 k5 v5_10 v5_12 v5_14 v5_28 v5_31 v5_6 v5_7 v5_29 v5_30 v5_15 v5_17 v5_11 v5_13 v5_16
    obtain ⟨u9,s9,h9,p9,b9,k9,v9_10⟩ := runOverflow ha h6 k6
    have tail : Segment e u5 s5 u9 s9 (eventsLog e a (l++[.overflow])) := by rw [appLog];exact p6.join p9
    exact ⟨u9,s9,h9,p1.join (p2.join (p3.join (p4.join (p5.join (tail))))),by rw [b9];exact b6,k9,by rw [v9_10];rfl⟩
  | @more n ws next idx k l r v ans room hi step rest ih =>
    change k+(n+1) = min a.validators (maximum a) at fuel
    obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_12,v1_14,v1_28,v1_31,v1_6,v1_7,v1_29,v1_30,v1_15,v1_5⟩ := runBound ha he pub small h keep g10 g12 g14 g28 g31 g6 g7 g29 g30 g15
    have pub1 : Published m a s1.mem ws next k := by rw [b1];exact pub
    rw [ite_eq_right (by omega)] at h1
    obtain ⟨u2,s2,h2,p2,b2,k2,v2_10,v2_12,v2_14,v2_28,v2_31,v2_6,v2_7,v2_29,v2_30,v2_15⟩ := runCount ha he pub1 small h1 k1 v1_10 v1_12 v1_14 v1_28 v1_31 v1_6 v1_7 v1_29 v1_30 v1_15 v1_5
    have pub2 : Published m a s2.mem ws next k := by rw [b2];exact pub1
    rw [ite_eq_right (by omega)] at h2
    obtain ⟨u3,s3,h3,p3,b3,k3,v3_10,v3_12,v3_14,v3_28,v3_31,v3_6,v3_7,v3_29,v3_30,v3_15⟩ := runFull ha he pub2 small valid h2 k2 v2_10 v2_12 v2_14 v2_28 v2_31 v2_6 v2_7 v2_29 v2_30 v2_15
    have pub3 : Published m a s3.mem ws next k := by rw [b3];exact pub2
    rw [ite_eq_right (Nat.not_le.mpr room)] at h3
    obtain ⟨u4,s4,h4,p4,b4,k4,v4_10,v4_12,v4_14,v4_28,v4_31,v4_6,v4_7,v4_29,v4_30,v4_15⟩ := runValid ha he pub3 small hi0 h3 k3 v3_10 v3_12 v3_14 v3_28 v3_31 v3_6 v3_7 v3_29 v3_30 v3_15
    have pub4 : Published m a s4.mem ws next k := by rw [b4];exact pub3
    rw [ite_eq_right (Nat.not_le.mpr hi)] at h4
    obtain ⟨u5,s5,h5,p5,b5,k5,v5_10,v5_12,v5_14,v5_28,v5_31,v5_6,v5_7,v5_29,v5_30,v5_15,v5_17,v5_11,v5_13,v5_16⟩ := runOpen ha he pub4 small hi h4 k4 v4_10 v4_12 v4_14 v4_28 v4_31 v4_6 v4_7 v4_29 v4_30 v4_15
    have pub5 : Published m a s5.mem ws next k := by rw [b5];exact pub4
    obtain ⟨u6,s6,h6,p6,b6,k6,info⟩ := visit ha he step hi (by omega) pub5 small h5 k5 v5_10 v5_12 v5_14 v5_28 v5_31 v5_6 v5_7 v5_29 v5_30 v5_15 v5_17 v5_11 v5_13 v5_16
    obtain ⟨pub6,v6_10,v6_12,v6_14,v6_28,v6_31,v6_6,v6_7,v6_29,v6_30,v6_15⟩ := info _ rfl
    have room' := step.size
    have len := he.validatorsLt
    obtain ⟨u7,s7,h7,p7,b7,k7,v7_10,v7_12,v7_14,v7_28,v7_31,v7_6,v7_7,v7_29,v7_30,v7_15⟩ := advanceIndex ha he hi (by omega) pub6 (by omega) h6 k6 v6_10 v6_12 v6_14 v6_28 v6_31 v6_6 v6_7 v6_29 v6_30 v6_15
    obtain ⟨u8,s8,h8,p8,b8,k8,endOk⟩ := ih (by change k+1+n = min a.validators (maximum a);omega) (by unfold advance;split <;> omega) b7 (by omega) h7 k7 v7_10 v7_12 v7_14 v7_28 v7_31 v7_6 v7_7 v7_29 v7_30 v7_15
    have tail : Segment e u5 s5 u8 s8 (eventsLog e a (l++(advanceSteps a idx++r))) := by rw [appLog,appLog];exact p6.join (p7.join (p8))
    exact ⟨u8,s8,h8,p1.join (p2.join (p3.join (p4.join (p5.join (tail))))),b8,k8,endOk⟩

end Lantern.Proofs.RISCV64.GetValidatorsSweepWithdrawals
