import LanternProofs.BuilderPaymentsSchedule
import LanternProofs.BuilderPaymentsRotation
import LanternProofs.RISCV64.ProcessBuilderPendingPayments.Settle

noncomputable section
namespace Lantern.Proofs.RISCV64.ProcessBuilderPendingPayments

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ProcessBuilderPendingPayments
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.ProcessBuilderPendingPayments

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)

variable {acc : Nat}

variable {path : Tape}

theorem traverseAll (ha : admitted e m a) (he : Entry m a) (en : sufficient a)
    (fuel : idx+n = a.validators) (small : acc < 2^64) (sumEq : acc+sum a n idx = total a)
    (orig : s.mem = m)
    (h : Ready e a.preset 108 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g13 : s.reg 13 = addr (a.out))
    (g15 : s.reg 15 = addr (entryAt a a.count))
    (g16 : s.reg 16 = addr (a.count))
    (g28 : s.reg 28 = addr (header a))
    (g14 : s.reg 14 = addr (a.validators - idx))
    (g11 : s.reg 11 = addr (record a idx))
    (g12 : s.reg 12 = addr (current a))
    (g17 : s.reg 17 = addr (acc)) :
    ∃ v t, Ready e a.preset (returnAt (lastFor a)) v t ∧
      Segment e u s v t (eventsLog e a (scan a n idx acc)) ∧
      Unchanged m a t.mem ∧
      Held e t ∧
      Result m a (t.reg 10).toNat t.mem := by
  induction n generalizing idx acc u s with
  | zero =>
    rw [sum,Nat.add_zero] at sumEq
    subst acc
    rw [lastFor,ite_eq_right (Nat.not_le.mpr small)]
    obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_13,v1_15,v1_16,v1_28,v1_14,v1_11,v1_12,v1_17⟩ := runTest ha he h keep g10 g13 g15 g16 g28 g14 g11 g12 g17
    rw [ite_eq_left (by omega)] at h1
    have o1 : s1.mem = m := by rw [b1,orig]
    obtain ⟨u2,s2,h2,p2,b2,k2,res⟩ := settleAll ha he en small o1 h1 k1 v1_10 v1_13 v1_15 v1_16 v1_28 v1_17
    exact ⟨u2,s2,h2,p1.join (p2),b2,k2,res⟩
  | succ n ih =>
    have hi : idx < a.validators := by omega
    rw [sum,term] at sumEq
    rw [scan]
    obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_13,v1_15,v1_16,v1_28,v1_14,v1_11,v1_12,v1_17⟩ := runTest ha he h keep g10 g13 g15 g16 g28 g14 g11 g12 g17
    rw [ite_eq_right (by omega)] at h1
    have o1 : s1.mem = m := by rw [b1,orig]
    obtain ⟨u2,s2,h2,p2,b2,k2,v2_10,v2_13,v2_15,v2_16,v2_28,v2_14,v2_11,v2_12,v2_17⟩ := runActivation ha he o1 hi h1 k1 v1_10 v1_13 v1_15 v1_16 v1_28 v1_14 v1_11 v1_12 v1_17
    by_cases c2 : current a < (a.activation idx).toNat
    · rw [ite_eq_left c2] at h2
      rw [ite_eq_left c2]
      rw [ite_eq_right (show ¬active a idx by unfold active;omega)] at sumEq
      obtain ⟨u3,s3,h3,p3,b3,k3,v3_10,v3_13,v3_15,v3_16,v3_28,v3_14,v3_11,v3_12,v3_17⟩ := runNext ha he hi h2 k2 v2_10 v2_13 v2_15 v2_16 v2_28 v2_14 v2_11 v2_12 v2_17
      have o3 : s3.mem = m := by rw [b3,b2,b1,orig]
      obtain ⟨u4,s4,h4,p4,b4,k4,res⟩ := ih (idx:=idx+1) (acc:=acc) (by omega) small (by omega) o3 h3 k3 v3_10 v3_13 v3_15 v3_16 v3_28 v3_14 v3_11 v3_12 v3_17
      exact ⟨u4,s4,h4,p1.join (p2.join (p3.join (p4))),b4,k4,res⟩
    rw [ite_eq_right c2] at h2
    rw [ite_eq_right c2]
    have o2 : s2.mem = m := by rw [b2,b1,orig]
    obtain ⟨u3,s3,h3,p3,b3,k3,v3_10,v3_13,v3_15,v3_16,v3_28,v3_14,v3_11,v3_12,v3_17⟩ := runExit ha he o2 hi h2 k2 v2_10 v2_13 v2_15 v2_16 v2_28 v2_14 v2_11 v2_12 v2_17
    by_cases c3 : (a.exitEpoch idx).toNat ≤ current a
    · rw [ite_eq_left c3] at h3
      rw [ite_eq_left c3]
      rw [ite_eq_right (show ¬active a idx by unfold active;omega)] at sumEq
      obtain ⟨u4,s4,h4,p4,b4,k4,v4_10,v4_13,v4_15,v4_16,v4_28,v4_14,v4_11,v4_12,v4_17⟩ := runNext ha he hi h3 k3 v3_10 v3_13 v3_15 v3_16 v3_28 v3_14 v3_11 v3_12 v3_17
      have o4 : s4.mem = m := by rw [b4,b3,b2,b1,orig]
      obtain ⟨u5,s5,h5,p5,b5,k5,res⟩ := ih (idx:=idx+1) (acc:=acc) (by omega) small (by omega) o4 h4 k4 v4_10 v4_13 v4_15 v4_16 v4_28 v4_14 v4_11 v4_12 v4_17
      exact ⟨u5,s5,h5,p1.join (p2.join (p3.join (p4.join (p5)))),b5,k5,res⟩
    rw [ite_eq_right c3] at h3
    rw [ite_eq_right c3]
    rw [ite_eq_left (show active a idx by unfold active;omega)] at sumEq
    have o3 : s3.mem = m := by rw [b3,b2,b1,orig]
    obtain ⟨u4,s4,h4,p4,b4,k4,v4_10,v4_13,v4_15,v4_16,v4_28,v4_14,v4_11,v4_12,v4_17,v4_6⟩ := runSum ha he o3 hi small h3 k3 v3_10 v3_13 v3_15 v3_16 v3_28 v3_14 v3_11 v3_12 v3_17
    by_cases c4 : 2^64 ≤ acc+(a.effective idx).toNat
    · rw [ite_eq_left c4] at h4
      rw [ite_eq_left c4]
      have bad : 2^64 ≤ total a := by omega
      rw [lastFor,ite_eq_left bad]
      obtain ⟨u5,s5,h5,p5,b5,k5,v5_10⟩ := runInvalid ha he h4 k4 v4_13
      have o4 : s4.mem = m := by rw [b4,b3,b2,b1,orig]
      rw [o4] at b5
      obtain ⟨fr,res⟩ := overflow he en bad b5
      exact ⟨u5,s5,h5,p1.join (p2.join (p3.join (p4.join (p5)))),fr,k5,by rw [v5_10];exact res⟩
    rw [ite_eq_right c4] at h4
    rw [ite_eq_right c4]
    obtain ⟨u5,s5,h5,p5,b5,k5,v5_10,v5_13,v5_15,v5_16,v5_28,v5_14,v5_11,v5_12,v5_17⟩ := runCommit ha he h4 k4 v4_10 v4_13 v4_15 v4_16 v4_28 v4_14 v4_11 v4_12 v4_17 v4_6
    obtain ⟨u6,s6,h6,p6,b6,k6,v6_10,v6_13,v6_15,v6_16,v6_28,v6_14,v6_11,v6_12,v6_17⟩ := runNext ha he hi h5 k5 v5_10 v5_13 v5_15 v5_16 v5_28 v5_14 v5_11 v5_12 v5_17
    have o6 : s6.mem = m := by rw [b6,b5,b4,b3,b2,b1,orig]
    obtain ⟨u7,s7,h7,p7,b7,k7,res⟩ := ih (idx:=idx+1) (acc:=acc+(a.effective idx).toNat) (by omega) (by omega) (by omega) o6 h6 k6 v6_10 v6_13 v6_15 v6_16 v6_28 v6_14 v6_11 v6_12 v6_17
    exact ⟨u7,s7,h7,p1.join (p2.join (p3.join (p4.join (p5.join (p6.join (p7)))))),b7,k7,res⟩

end Lantern.Proofs.RISCV64.ProcessBuilderPendingPayments
