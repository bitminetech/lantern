import LanternProofs.RISCV64.ProcessBuilderPendingPayments.Copy
import LanternProofs.BuilderPaymentsSchedule
import LanternProofs.BuilderPaymentsRotation
import LanternProofs.RISCV64.ProcessBuilderPendingPayments.Rotation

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

theorem releaseAll (ha : admitted e m a) (he : Entry m a) (en : sufficient a) (ok : total a < 2^64)
    (hpr : Progress m a s.mem idx) (fuel : idx+n = slots a)
    (h : Ready e a.preset (if idx < slots a then 212 else 280) u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (pay a (7 * idx)))
    (g12 : s.reg 12 = addr (slots a - idx))
    (g13 : s.reg 13 = addr (a.out))
    (g14 : s.reg 14 = addr (quorum a))
    (g15 : s.reg 15 = addr (entryAt a (a.count+(indices a idx).length)))
    (g16 : s.reg 16 = addr (a.count+(indices a idx).length))
    (g28 : s.reg 28 = addr (header a)) :
    ∃ v t, Ready e a.preset 336 v t ∧
      Segment e u s v t (eventsLog e a (releasesAt a n idx)) ∧
      Unchanged m a t.mem ∧
      Held e t ∧
      Result m a (t.reg 10).toNat t.mem := by
  induction n generalizing idx u s with
  | zero =>
    rw [ite_eq_right (by omega)] at h
    have eq : idx = slots a := by omega
    subst idx
    obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_13,v1_11⟩ := runCount ha he en h keep g10 g13 g11 g16 g28
    obtain ⟨u2,s2,h2,p2,b2,k2,v2_10,v2_11,v2_12,v2_13⟩ := runPrepare ha he h1 k1 v1_10 v1_13 v1_11
    have rot := startRotation he en hpr b1
    rw [← b2] at rot
    have ht : Ready e a.preset (if 0 < 7*slots a then 300 else 328) u2 s2 := by rw [ite_eq_left (by have := slotBounds a;omega)];exact h2
    obtain ⟨u3,s3,h3,p3,b3,k3,res⟩ := rotateAll ha he en ok rot (Nat.zero_add _) ht k2 v2_10 v2_11 v2_12 v2_13
    exact ⟨u3,s3,h3,p1.join (p2.join (p3)),b3,k3,res⟩
  | succ n ih =>
    have hi : idx < slots a := by omega
    rw [ite_eq_left hi] at h
    rw [releasesAt]
    obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_11,v1_12,v1_13,v1_14,v1_15,v1_16,v1_28⟩ := runWeight ha he (hpr.words _ (by omega)) hi ok h keep g10 g11 g12 g13 g14 g15 g16 g28
    have pre : Progress m a s1.mem idx := by rw [b1];exact hpr
    by_cases c1 : weight a idx < quorum a
    · rw [ite_eq_left c1] at h1
      rw [ite_eq_left c1]
      have no : accepted a idx ≠ true := by simp [accepted,Nat.not_le.mpr c1]
      obtain ⟨u2,s2,h2,p2,b2,k2,v2_10,v2_11,v2_12,v2_13,v2_14,v2_15,v2_16,v2_28⟩ := runBump ha he hi h1 k1 v1_10 v1_11 v1_12 v1_13 v1_14 v1_15 v1_16 v1_28
      have nx := pre.skip no
      rw [← b2] at nx
      have eq := excluded no
      rw [← eq] at v2_15
      rw [← eq] at v2_16
      obtain ⟨u3,s3,h3,p3,b3,k3,res⟩ := ih nx (by omega) h2 k2 v2_10 v2_11 v2_12 v2_13 v2_14 v2_15 v2_16 v2_28
      exact ⟨u3,s3,h3,p1.join (p2.join (p3)),b3,k3,res⟩
    rw [ite_eq_right c1] at h1
    rw [ite_eq_right c1,List.cons_append]
    have yes : accepted a idx = true := by simp [accepted,Nat.le_of_not_gt c1]
    obtain ⟨u2,s2,h2,p2,b2,k2,v2_10,v2_11,v2_12,v2_13,v2_14,v2_15,v2_16,v2_28⟩ := copyAll ha he en pre hi yes h1 k1 v1_10 v1_11 v1_12 v1_13 v1_14 v1_15 v1_16 v1_28
    obtain ⟨u3,s3,h3,p3,b3,k3,v3_10,v3_11,v3_12,v3_13,v3_14,v3_15,v3_16,v3_28⟩ := runBump ha he hi h2 k2 v2_10 v2_11 v2_12 v2_13 v2_14 v2_15 v2_16 v2_28
    rw [← b3] at b2
    obtain ⟨u4,s4,h4,p4,b4,k4,res⟩ := ih b2 (by omega) h3 k3 v3_10 v3_11 v3_12 v3_13 v3_14 v3_15 v3_16 v3_28
    rw [show eventsLog e a (.weight idx :: _) = weightLog e a idx ++ eventsLog e a _ from rfl,appLog]
    exact ⟨u4,s4,h4,p1.join (p2.join (p3.join (p4))),b4,k4,res⟩

end Lantern.Proofs.RISCV64.ProcessBuilderPendingPayments
