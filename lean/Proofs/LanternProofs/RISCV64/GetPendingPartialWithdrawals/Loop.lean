import LanternProofs.PartialSweepAmounts
import LanternProofs.GetPendingPartialWithdrawals
import LanternProofs.RISCV64.GetPendingPartialWithdrawals.Advance

noncomputable section
namespace Lantern.Proofs.RISCV64.GetPendingPartialWithdrawals

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.GetPendingPartialWithdrawals
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.GetPendingPartialWithdrawals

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
    (valid : a.used ≤ limit a) (sweep : Sweep m a n ws next k ans path)
    (fuel : k+n = visits a)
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
    (g29 : s.reg 29 = addr (a.queued))
    (g30 : s.reg 30 = addr (epoch a))
    (g15 : s.reg 15 = addr (pending a k)) :
    ∃ v t, Ready e a.mode (returnAt (terminal ans)) v t ∧
      Segment e u s v t (eventsLog e a (path)) ∧
      Lantern.Proofs.GetPendingPartialWithdrawals.Frame m a t.mem ∧
      Held e t ∧
      Post m a (t.reg 10).toNat t.mem ans := by
  induction sweep generalizing u s with
  | @done ws next k =>
    change k+0 = a.queued at fuel
    obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_12,v1_14,v1_28,v1_31,v1_6,v1_7,v1_29,v1_30,v1_15⟩ := runBound ha he pub small h keep g10 g12 g14 g28 g31 g6 g7 g29 g30 g15
    have pub1 : Published m a s1.mem ws next k := by rw [b1];exact pub
    rw [ite_eq_left (by omega)] at h1
    obtain ⟨u9,s9,h9,p9,b9,k9,v9_10⟩ := runDone ha h1 k1
    exact ⟨u9,s9,h9,p1.join (p9),by rw [b9];exact frame pub1 small,k9,by rw [v9_10,b9];exact ⟨rfl,pub1⟩⟩
  | @portionFull n ws next k stop =>
    change k+(n+1) = a.queued at fuel
    obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_12,v1_14,v1_28,v1_31,v1_6,v1_7,v1_29,v1_30,v1_15⟩ := runBound ha he pub small h keep g10 g12 g14 g28 g31 g6 g7 g29 g30 g15
    have pub1 : Published m a s1.mem ws next k := by rw [b1];exact pub
    rw [ite_eq_right (by omega)] at h1
    obtain ⟨u2,s2,h2,p2,b2,k2,v2_10,v2_12,v2_14,v2_28,v2_31,v2_6,v2_7,v2_29,v2_30,v2_15,v2_5⟩ := runCount ha he pub1 small h1 k1 v1_10 v1_12 v1_14 v1_28 v1_31 v1_6 v1_7 v1_29 v1_30 v1_15
    have pub2 : Published m a s2.mem ws next k := by rw [b2];exact pub1
    rw [ite_eq_left stop] at h2
    obtain ⟨u9,s9,h9,p9,b9,k9,v9_10⟩ := runDone ha h2 k2
    exact ⟨u9,s9,h9,p1.join (p2.join (p9)),by rw [b9];exact frame pub2 small,k9,by rw [v9_10,b9];exact ⟨rfl,pub2⟩⟩
  | @full n ws next k lt stop =>
    change k+(n+1) = a.queued at fuel
    obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_12,v1_14,v1_28,v1_31,v1_6,v1_7,v1_29,v1_30,v1_15⟩ := runBound ha he pub small h keep g10 g12 g14 g28 g31 g6 g7 g29 g30 g15
    have pub1 : Published m a s1.mem ws next k := by rw [b1];exact pub
    rw [ite_eq_right (by omega)] at h1
    obtain ⟨u2,s2,h2,p2,b2,k2,v2_10,v2_12,v2_14,v2_28,v2_31,v2_6,v2_7,v2_29,v2_30,v2_15,v2_5⟩ := runCount ha he pub1 small h1 k1 v1_10 v1_12 v1_14 v1_28 v1_31 v1_6 v1_7 v1_29 v1_30 v1_15
    have pub2 : Published m a s2.mem ws next k := by rw [b2];exact pub1
    rw [ite_eq_right (by omega)] at h2
    obtain ⟨u3,s3,h3,p3,b3,k3,v3_10,v3_12,v3_14,v3_28,v3_31,v3_6,v3_7,v3_29,v3_30,v3_15⟩ := runFull ha he pub2 small valid h2 k2 v2_10 v2_12 v2_14 v2_28 v2_31 v2_6 v2_7 v2_29 v2_30 v2_15 v2_5
    have pub3 : Published m a s3.mem ws next k := by rw [b3];exact pub2
    rw [ite_eq_left stop] at h3
    obtain ⟨u9,s9,h9,p9,b9,k9,v9_10⟩ := runDone ha h3 k3
    exact ⟨u9,s9,h9,p1.join (p2.join (p3.join (p9))),by rw [b9];exact frame pub3 small,k9,by rw [v9_10,b9];exact ⟨rfl,pub3⟩⟩
  | @future n ws next k room early =>
    change k+(n+1) = a.queued at fuel
    unfold bound at room
    have hq : k < a.queued := by omega
    obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_12,v1_14,v1_28,v1_31,v1_6,v1_7,v1_29,v1_30,v1_15⟩ := runBound ha he pub small h keep g10 g12 g14 g28 g31 g6 g7 g29 g30 g15
    have pub1 : Published m a s1.mem ws next k := by rw [b1];exact pub
    rw [ite_eq_right (by omega)] at h1
    obtain ⟨u2,s2,h2,p2,b2,k2,v2_10,v2_12,v2_14,v2_28,v2_31,v2_6,v2_7,v2_29,v2_30,v2_15,v2_5⟩ := runCount ha he pub1 small h1 k1 v1_10 v1_12 v1_14 v1_28 v1_31 v1_6 v1_7 v1_29 v1_30 v1_15
    have pub2 : Published m a s2.mem ws next k := by rw [b2];exact pub1
    rw [ite_eq_right (by omega)] at h2
    obtain ⟨u3,s3,h3,p3,b3,k3,v3_10,v3_12,v3_14,v3_28,v3_31,v3_6,v3_7,v3_29,v3_30,v3_15⟩ := runFull ha he pub2 small valid h2 k2 v2_10 v2_12 v2_14 v2_28 v2_31 v2_6 v2_7 v2_29 v2_30 v2_15 v2_5
    have pub3 : Published m a s3.mem ws next k := by rw [b3];exact pub2
    rw [ite_eq_right (by omega)] at h3
    obtain ⟨u4,s4,h4,p4,b4,k4,v4_10,v4_12,v4_14,v4_28,v4_31,v4_6,v4_7,v4_29,v4_30,v4_15⟩ := runDue ha he pub3 small hq h3 k3 v3_10 v3_12 v3_14 v3_28 v3_31 v3_6 v3_7 v3_29 v3_30 v3_15
    have pub4 : Published m a s4.mem ws next k := by rw [b4];exact pub3
    rw [ite_eq_left early] at h4
    obtain ⟨u9,s9,h9,p9,b9,k9,v9_10⟩ := runDone ha h4 k4
    exact ⟨u9,s9,h9,p1.join (p2.join (p3.join (p4.join (p9)))),by rw [b9];exact frame pub4 small,k9,by rw [v9_10,b9];exact ⟨rfl,pub4⟩⟩
  | @bad n ws next k room time bad =>
    change k+(n+1) = a.queued at fuel
    unfold bound at room
    have hq : k < a.queued := by omega
    obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_12,v1_14,v1_28,v1_31,v1_6,v1_7,v1_29,v1_30,v1_15⟩ := runBound ha he pub small h keep g10 g12 g14 g28 g31 g6 g7 g29 g30 g15
    have pub1 : Published m a s1.mem ws next k := by rw [b1];exact pub
    rw [ite_eq_right (by omega)] at h1
    obtain ⟨u2,s2,h2,p2,b2,k2,v2_10,v2_12,v2_14,v2_28,v2_31,v2_6,v2_7,v2_29,v2_30,v2_15,v2_5⟩ := runCount ha he pub1 small h1 k1 v1_10 v1_12 v1_14 v1_28 v1_31 v1_6 v1_7 v1_29 v1_30 v1_15
    have pub2 : Published m a s2.mem ws next k := by rw [b2];exact pub1
    rw [ite_eq_right (by omega)] at h2
    obtain ⟨u3,s3,h3,p3,b3,k3,v3_10,v3_12,v3_14,v3_28,v3_31,v3_6,v3_7,v3_29,v3_30,v3_15⟩ := runFull ha he pub2 small valid h2 k2 v2_10 v2_12 v2_14 v2_28 v2_31 v2_6 v2_7 v2_29 v2_30 v2_15 v2_5
    have pub3 : Published m a s3.mem ws next k := by rw [b3];exact pub2
    rw [ite_eq_right (by omega)] at h3
    obtain ⟨u4,s4,h4,p4,b4,k4,v4_10,v4_12,v4_14,v4_28,v4_31,v4_6,v4_7,v4_29,v4_30,v4_15⟩ := runDue ha he pub3 small hq h3 k3 v3_10 v3_12 v3_14 v3_28 v3_31 v3_6 v3_7 v3_29 v3_30 v3_15
    have pub4 : Published m a s4.mem ws next k := by rw [b4];exact pub3
    rw [ite_eq_right (by omega)] at h4
    obtain ⟨u5,s5,h5,p5,b5,k5,v5_10,v5_12,v5_14,v5_28,v5_31,v5_6,v5_7,v5_29,v5_30,v5_15,v5_17⟩ := runValid ha he pub4 small hq h4 k4 v4_10 v4_12 v4_14 v4_28 v4_31 v4_6 v4_7 v4_29 v4_30 v4_15
    have pub5 : Published m a s5.mem ws next k := by rw [b5];exact pub4
    rw [ite_eq_left bad] at h5
    obtain ⟨u9,s9,h9,p9,b9,k9,v9_10⟩ := runBad ha h5 k5
    exact ⟨u9,s9,h9,p1.join (p2.join (p3.join (p4.join (p5.join (p9))))),by rw [b9];exact frame pub5 small,k9,by rw [v9_10];rfl⟩
  | @overflow n ws next k l room time hi step =>
    change k+(n+1) = a.queued at fuel
    unfold bound at room
    have hq : k < a.queued := by omega
    obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_12,v1_14,v1_28,v1_31,v1_6,v1_7,v1_29,v1_30,v1_15⟩ := runBound ha he pub small h keep g10 g12 g14 g28 g31 g6 g7 g29 g30 g15
    have pub1 : Published m a s1.mem ws next k := by rw [b1];exact pub
    rw [ite_eq_right (by omega)] at h1
    obtain ⟨u2,s2,h2,p2,b2,k2,v2_10,v2_12,v2_14,v2_28,v2_31,v2_6,v2_7,v2_29,v2_30,v2_15,v2_5⟩ := runCount ha he pub1 small h1 k1 v1_10 v1_12 v1_14 v1_28 v1_31 v1_6 v1_7 v1_29 v1_30 v1_15
    have pub2 : Published m a s2.mem ws next k := by rw [b2];exact pub1
    rw [ite_eq_right (by omega)] at h2
    obtain ⟨u3,s3,h3,p3,b3,k3,v3_10,v3_12,v3_14,v3_28,v3_31,v3_6,v3_7,v3_29,v3_30,v3_15⟩ := runFull ha he pub2 small valid h2 k2 v2_10 v2_12 v2_14 v2_28 v2_31 v2_6 v2_7 v2_29 v2_30 v2_15 v2_5
    have pub3 : Published m a s3.mem ws next k := by rw [b3];exact pub2
    rw [ite_eq_right (by omega)] at h3
    obtain ⟨u4,s4,h4,p4,b4,k4,v4_10,v4_12,v4_14,v4_28,v4_31,v4_6,v4_7,v4_29,v4_30,v4_15⟩ := runDue ha he pub3 small hq h3 k3 v3_10 v3_12 v3_14 v3_28 v3_31 v3_6 v3_7 v3_29 v3_30 v3_15
    have pub4 : Published m a s4.mem ws next k := by rw [b4];exact pub3
    rw [ite_eq_right (by omega)] at h4
    obtain ⟨u5,s5,h5,p5,b5,k5,v5_10,v5_12,v5_14,v5_28,v5_31,v5_6,v5_7,v5_29,v5_30,v5_15,v5_17⟩ := runValid ha he pub4 small hq h4 k4 v4_10 v4_12 v4_14 v4_28 v4_31 v4_6 v4_7 v4_29 v4_30 v4_15
    have pub5 : Published m a s5.mem ws next k := by rw [b5];exact pub4
    rw [ite_eq_right (by omega)] at h5
    obtain ⟨u6,s6,h6,p6,b6,k6,v6_10,v6_12,v6_14,v6_28,v6_31,v6_6,v6_7,v6_29,v6_30,v6_15,v6_17,v6_11,v6_13,v6_16⟩ := runOpen (idx:=target m a k) ha he pub5 small h5 k5 v5_10 v5_12 v5_14 v5_28 v5_31 v5_6 v5_7 v5_29 v5_30 v5_15 v5_17
    have pub6 : Published m a s6.mem ws next k := by rw [b6];exact pub5
    obtain ⟨u7,s7,h7,p7,b7,k7,info⟩ := visit ha he step hi hq (by omega) pub6 small h6 k6 v6_10 v6_12 v6_14 v6_28 v6_31 v6_6 v6_7 v6_29 v6_30 v6_15 v6_17 v6_11 v6_13 v6_16
    obtain ⟨u9,s9,h9,p9,b9,k9,v9_10⟩ := runOverflow ha h7 k7
    have tail : Segment e u6 s6 u9 s9 (eventsLog e a (l++[.overflow])) := by rw [appLog];exact p7.join p9
    exact ⟨u9,s9,h9,p1.join (p2.join (p3.join (p4.join (p5.join (p6.join (tail)))))),by rw [b9];exact b7,k9,by rw [v9_10];rfl⟩
  | @more n ws next k l r v ans room time hi step rest ih =>
    change k+(n+1) = a.queued at fuel
    unfold bound at room
    have hq : k < a.queued := by omega
    obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_12,v1_14,v1_28,v1_31,v1_6,v1_7,v1_29,v1_30,v1_15⟩ := runBound ha he pub small h keep g10 g12 g14 g28 g31 g6 g7 g29 g30 g15
    have pub1 : Published m a s1.mem ws next k := by rw [b1];exact pub
    rw [ite_eq_right (by omega)] at h1
    obtain ⟨u2,s2,h2,p2,b2,k2,v2_10,v2_12,v2_14,v2_28,v2_31,v2_6,v2_7,v2_29,v2_30,v2_15,v2_5⟩ := runCount ha he pub1 small h1 k1 v1_10 v1_12 v1_14 v1_28 v1_31 v1_6 v1_7 v1_29 v1_30 v1_15
    have pub2 : Published m a s2.mem ws next k := by rw [b2];exact pub1
    rw [ite_eq_right (by omega)] at h2
    obtain ⟨u3,s3,h3,p3,b3,k3,v3_10,v3_12,v3_14,v3_28,v3_31,v3_6,v3_7,v3_29,v3_30,v3_15⟩ := runFull ha he pub2 small valid h2 k2 v2_10 v2_12 v2_14 v2_28 v2_31 v2_6 v2_7 v2_29 v2_30 v2_15 v2_5
    have pub3 : Published m a s3.mem ws next k := by rw [b3];exact pub2
    rw [ite_eq_right (by omega)] at h3
    obtain ⟨u4,s4,h4,p4,b4,k4,v4_10,v4_12,v4_14,v4_28,v4_31,v4_6,v4_7,v4_29,v4_30,v4_15⟩ := runDue ha he pub3 small hq h3 k3 v3_10 v3_12 v3_14 v3_28 v3_31 v3_6 v3_7 v3_29 v3_30 v3_15
    have pub4 : Published m a s4.mem ws next k := by rw [b4];exact pub3
    rw [ite_eq_right (by omega)] at h4
    obtain ⟨u5,s5,h5,p5,b5,k5,v5_10,v5_12,v5_14,v5_28,v5_31,v5_6,v5_7,v5_29,v5_30,v5_15,v5_17⟩ := runValid ha he pub4 small hq h4 k4 v4_10 v4_12 v4_14 v4_28 v4_31 v4_6 v4_7 v4_29 v4_30 v4_15
    have pub5 : Published m a s5.mem ws next k := by rw [b5];exact pub4
    rw [ite_eq_right (by omega)] at h5
    obtain ⟨u6,s6,h6,p6,b6,k6,v6_10,v6_12,v6_14,v6_28,v6_31,v6_6,v6_7,v6_29,v6_30,v6_15,v6_17,v6_11,v6_13,v6_16⟩ := runOpen (idx:=target m a k) ha he pub5 small h5 k5 v5_10 v5_12 v5_14 v5_28 v5_31 v5_6 v5_7 v5_29 v5_30 v5_15 v5_17
    have pub6 : Published m a s6.mem ws next k := by rw [b6];exact pub5
    obtain ⟨u7,s7,h7,p7,b7,k7,info⟩ := visit ha he step hi hq (by omega) pub6 small h6 k6 v6_10 v6_12 v6_14 v6_28 v6_31 v6_6 v6_7 v6_29 v6_30 v6_15 v6_17 v6_11 v6_13 v6_16
    obtain ⟨pub7,v7_10,v7_12,v7_14,v7_28,v7_31,v7_6,v7_7,v7_29,v7_30,v7_15⟩ := info _ rfl
    have room' := step.size
    have len := he.queuedLt
    obtain ⟨u8,s8,h8,p8,b8,k8,v8_10,v8_12,v8_14,v8_28,v8_31,v8_6,v8_7,v8_29,v8_30,v8_15⟩ := advanceIndex ha he (by omega) pub7 (by omega) h7 k7 v7_10 v7_12 v7_14 v7_28 v7_31 v7_6 v7_7 v7_29 v7_30 v7_15
    obtain ⟨u9,s9,h9,p9,b9,k9,endOk⟩ := ih (by change k+1+n = a.queued;omega) b8 (by omega) h8 k8 v8_10 v8_12 v8_14 v8_28 v8_31 v8_6 v8_7 v8_29 v8_30 v8_15
    have tail : Segment e u6 s6 u9 s9 (eventsLog e a (l++(.cycle :: .increment :: r))) := by rw [appLog];exact p7.join (p8.join (p9))
    exact ⟨u9,s9,h9,p1.join (p2.join (p3.join (p4.join (p5.join (p6.join (tail)))))),b9,k9,endOk⟩

end Lantern.Proofs.RISCV64.GetPendingPartialWithdrawals
