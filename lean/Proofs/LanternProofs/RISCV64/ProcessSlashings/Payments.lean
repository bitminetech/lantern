import LanternProofs.RISCV64.ProcessSlashings.Cost
import LanternProofs.RISCV64.ProcessSlashings.Charge
import LanternProofs.SlashingPenaltySchedule
import LanternProofs.RISCV64.ProcessSlashings.Checks

noncomputable section
namespace Lantern.Proofs.RISCV64.ProcessSlashings

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ProcessSlashings
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.ProcessSlashings

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Mode}


variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {acc : Nat} {xs : Array UInt64}

variable {path : Tape}

theorem paymentAll (ha : admitted e m a) (he : Entry m a) (ok : safe a)
    (read : Progress m a s.mem xs) (fuel : idx+n = a.validators)
    (h : Ready e a.mode 264 u s)
    (keep : Held e s)
    (g13 : s.reg 13 = addr (a.out))
    (g11 : s.reg 11 = addr (record a idx))
    (g14 : s.reg 14 = addr (a.validators - idx))
    (g10 : s.reg 10 = addr (due a))
    (g15 : s.reg 15 = addr (cell a idx))
    (g16 : s.reg 16 = addr (rate a))
    (g17 : s.reg 17 = addr (divisor a))
    (g28 : s.reg 28 = addr (1000000000)) :
    ∃ v t, Ready e a.mode (returnAt (payEnd a n idx)) v t ∧
      Segment e u s v t (eventsLog e a (payments a n idx xs)) ∧
      Unchanged m a t.mem ∧
      Held e t ∧
      t.reg 10 = addr 0 ∧
      Settled m a idx xs t.mem := by
  induction n generalizing idx xs u s with
  | zero =>
    have eq : idx = a.validators := by omega
    subst idx
    obtain ⟨u1,s1,h1,p1,b1,k1,v1_13,v1_11,v1_14,v1_10,v1_15,v1_16,v1_17,v1_28⟩ := runScan ha he h keep g13 g11 g14 g10 g15 g16 g17 g28
    rw [ite_eq_left (by omega)] at h1
    have read1 : Progress m a s1.mem xs := by rw [b1];exact read
    obtain ⟨u2,s2,h2,p2,b2,k2,v2_10⟩ := runDone ha he h1 k1 v1_13
    obtain ⟨fr,pub⟩ := publishResult he read1 b2
    exact ⟨u2,s2,h2,p1.join (p2),fr,k2,v2_10,⟨xs,0,.done xs,pub⟩⟩
  | succ n ih =>
    have hi : idx < a.validators := by omega
    rw [payEnd,payments]
    obtain ⟨u1,s1,h1,p1,b1,k1,v1_13,v1_11,v1_14,v1_10,v1_15,v1_16,v1_17,v1_28⟩ := runScan ha he h keep g13 g11 g14 g10 g15 g16 g17 g28
    rw [ite_eq_right (by omega)] at h1
    have read1 : Progress m a s1.mem xs := by rw [b1];exact read
    obtain ⟨u2,s2,h2,p2,b2,k2,v2_13,v2_11,v2_14,v2_10,v2_15,v2_16,v2_17,v2_28⟩ := checkDue ha he read1 hi h1 k1 v1_13 v1_11 v1_14 v1_10 v1_15 v1_16 v1_17 v1_28
    by_cases c2 : selected a idx = true
    · rw [ite_eq_left c2] at h2
      rw [ite_eq_left c2,ite_eq_left c2]
      obtain ⟨u3,s3,h3,p3,b3,k3,v3_13,v3_11,v3_14,v3_10,v3_15,v3_16,v3_17,v3_28,amt⟩ := calculate ha he b2 hi ok h2 k2 v2_13 v2_11 v2_14 v2_10 v2_15 v2_16 v2_17 v2_28
      by_cases c3 : valid a idx
      · rw [ite_eq_left c3] at h3
        rw [ite_eq_left c3,ite_eq_left c3]
        obtain ⟨u4,s4,h4,p4,b4,k4,v4_13,v4_11,v4_14,v4_10,v4_15,v4_16,v4_17,v4_28⟩ := applyDebit ha he b3 hi c3 h3 k3 v3_13 v3_11 v3_14 v3_10 v3_15 v3_16 v3_17 v3_28 (amt c3)
        obtain ⟨u5,s5,h5,p5,b5,k5,v5_13,v5_11,v5_14,v5_10,v5_15,v5_16,v5_17,v5_28⟩ := runAdvance ha he hi h4 k4 v4_13 v4_11 v4_14 v4_10 v4_15 v4_16 v4_17 v4_28
        rw [← b5] at b4
        obtain ⟨u6,s6,h6,p6,b6,k6,status,res⟩ := ih (idx:=idx+1) b4 (by omega) h5 k5 v5_13 v5_11 v5_14 v5_10 v5_15 v5_16 v5_17 v5_28
        rw [show eventsLog e a (.scan :: _) = scanLog e a ++ eventsLog e a _ from rfl,appLog,appLog,appLog]
        exact ⟨u6,s6,h6,p1.join (p2.join (p3.join (p4.join (p5.join (p6))))),b6,k6,status,res.charge hi c2 c3⟩
      rw [ite_eq_right c3] at h3
      rw [ite_eq_right c3,ite_eq_right c3]
      obtain ⟨u4,s4,h4,p4,b4,k4,v4_10⟩ := runInvalid ha he h3 k3 v3_13
      obtain ⟨fr,pub⟩ := publishResult he b3 b4
      rw [show eventsLog e a (.scan :: _) = scanLog e a ++ eventsLog e a _ from rfl,appLog,appLog]
      exact ⟨u4,s4,h4,p1.join (p2.join (p3.join (p4))),fr,k4,v4_10,⟨xs,4,.overflow hi c2 c3,pub⟩⟩
    rw [ite_eq_right c2] at h2
    rw [ite_eq_right c2,ite_eq_right c2]
    obtain ⟨u3,s3,h3,p3,b3,k3,v3_13,v3_11,v3_14,v3_10,v3_15,v3_16,v3_17,v3_28⟩ := runAdvance ha he hi h2 k2 v2_13 v2_11 v2_14 v2_10 v2_15 v2_16 v2_17 v2_28
    rw [← b3] at b2
    obtain ⟨u4,s4,h4,p4,b4,k4,status,res⟩ := ih (idx:=idx+1) b2 (by omega) h3 k3 v3_13 v3_11 v3_14 v3_10 v3_15 v3_16 v3_17 v3_28
    rw [show eventsLog e a (.scan :: _) = scanLog e a ++ eventsLog e a _ from rfl,appLog]
    exact ⟨u4,s4,h4,p1.join (p2.join (p3.join (p4))),b4,k4,status,res.skip hi (by simpa using c2)⟩

end Lantern.Proofs.RISCV64.ProcessSlashings
