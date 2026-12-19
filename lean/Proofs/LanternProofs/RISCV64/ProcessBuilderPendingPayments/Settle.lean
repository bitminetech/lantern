import LanternProofs.BuilderPaymentsSchedule
import LanternProofs.BuilderPaymentsRotation
import LanternProofs.RISCV64.ProcessBuilderPendingPayments.Release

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

theorem settleAll (ha : admitted e m a) (he : Entry m a) (en : sufficient a) (ok : total a < 2^64)
    (orig : s.mem = m)
    (h : Ready e a.preset 156 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g13 : s.reg 13 = addr (a.out))
    (g15 : s.reg 15 = addr (entryAt a a.count))
    (g16 : s.reg 16 = addr (a.count))
    (g28 : s.reg 28 = addr (header a))
    (g17 : s.reg 17 = addr (total a)) :
    ∃ v t, Ready e a.preset 336 v t ∧
      Segment e u s v t (eventsLog e a (settle a)) ∧
      Unchanged m a t.mem ∧
      Held e t ∧
      Result m a (t.reg 10).toNat t.mem := by
  obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_13,v1_15,v1_16,v1_28,v1_17,v1_5⟩ := runFloor ha he ok h keep g10 g13 g15 g16 g28 g17
  unfold settle
  by_cases c1 : 1000000000 ≤ total a
  · rw [ite_eq_left c1] at h1
    rw [ite_eq_left c1]
    obtain ⟨u2,s2,h2,p2,b2,k2,v2_10,v2_13,v2_15,v2_16,v2_28,v2_5,v2_14⟩ := runScale ha he ok h1 k1 v1_10 v1_13 v1_15 v1_16 v1_28 v1_17
    obtain ⟨u3,s3,h3,p3,b3,k3,v3_10,v3_13,v3_15,v3_16,v3_28,v3_14⟩ := runDivide ha he ok h2 k2 v2_10 v2_13 v2_15 v2_16 v2_28 v2_5 v2_14
    have eq : scaled a (total a) / 10 = quorum a := by
      unfold quorum BuilderPaymentQuorum.quorum scaled unit slots
      rw [Nat.max_eq_right c1,Nat.mul_comm]
    rw [eq] at v3_14
    obtain ⟨u4,s4,h4,p4,b4,k4,v4_10,v4_11,v4_12,v4_13,v4_14,v4_15,v4_16,v4_28⟩ := runWindow ha he h3 k3 v3_10 v3_13 v3_15 v3_16 v3_28 v3_14
    have o4 : s4.mem = m := by rw [b4,b3,b2,b1,orig]
    have pre : Progress m a s4.mem 0 := by rw [o4];exact Lantern.Proofs.ProcessBuilderPendingPayments.begin he
    have ht : Ready e a.preset (if 0 < slots a then 212 else 280) u4 s4 := by rw [ite_eq_left (by have := slotBounds a;omega)];exact h4
    obtain ⟨u5,s5,h5,p5,b5,k5,res⟩ := releaseAll ha he en ok pre (Nat.zero_add _) ht k4 v4_10 v4_11 v4_12 v4_13 v4_14 v4_15 v4_16 v4_28
    exact ⟨u5,s5,h5,p1.join (p2.join (p3.join (p4.join (p5)))),b5,k5,res⟩
  rw [ite_eq_right c1] at h1
  rw [ite_eq_right c1]
  obtain ⟨u2,s2,h2,p2,b2,k2,v2_10,v2_13,v2_15,v2_16,v2_28,v2_17⟩ := runRaise ha he h1 k1 v1_10 v1_13 v1_15 v1_16 v1_28 v1_5
  obtain ⟨u3,s3,h3,p3,b3,k3,v3_10,v3_13,v3_15,v3_16,v3_28,v3_5,v3_14⟩ := runScale ha he (show 1000000000 < 2^64 by decide) h2 k2 v2_10 v2_13 v2_15 v2_16 v2_28 v2_17
  obtain ⟨u4,s4,h4,p4,b4,k4,v4_10,v4_13,v4_15,v4_16,v4_28,v4_14⟩ := runDivide ha he (show 1000000000 < 2^64 by decide) h3 k3 v3_10 v3_13 v3_15 v3_16 v3_28 v3_5 v3_14
  have eq : scaled a 1000000000 / 10 = quorum a := by
    unfold quorum BuilderPaymentQuorum.quorum scaled unit slots
    rw [Nat.max_eq_left (by omega),Nat.mul_comm]
  rw [eq] at v4_14
  obtain ⟨u5,s5,h5,p5,b5,k5,v5_10,v5_11,v5_12,v5_13,v5_14,v5_15,v5_16,v5_28⟩ := runWindow ha he h4 k4 v4_10 v4_13 v4_15 v4_16 v4_28 v4_14
  have o5 : s5.mem = m := by rw [b5,b4,b3,b2,b1,orig]
  have pre : Progress m a s5.mem 0 := by rw [o5];exact Lantern.Proofs.ProcessBuilderPendingPayments.begin he
  have ht : Ready e a.preset (if 0 < slots a then 212 else 280) u5 s5 := by rw [ite_eq_left (by have := slotBounds a;omega)];exact h5
  obtain ⟨u6,s6,h6,p6,b6,k6,res⟩ := releaseAll ha he en ok pre (Nat.zero_add _) ht k5 v5_10 v5_11 v5_12 v5_13 v5_14 v5_15 v5_16 v5_28
  exact ⟨u6,s6,h6,p1.join (p2.join (p3.join (p4.join (p5.join (p6))))),b6,k6,res⟩

end Lantern.Proofs.RISCV64.ProcessBuilderPendingPayments
