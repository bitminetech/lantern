import LanternProofs.SlashingPenaltySchedule
import LanternProofs.RISCV64.ProcessSlashings.Payments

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

theorem enterAll (ha : admitted e m a) (he : Entry m a) (en : sufficient a) (ok : safe a)
    (orig : s.mem = m)
    (h : Ready e a.mode 224 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g13 : s.reg 13 = addr (a.out))
    (g7 : s.reg 7 = addr (field a))
    (g16 : s.reg 16 = addr (rate a))
    (g17 : s.reg 17 = addr (divisor a))
    (g28 : s.reg 28 = addr (1000000000)) :
    ∃ v t, Ready e a.mode (returnAt (payEnd a a.validators 0)) v t ∧
      Segment e u s v t (eventsLog e a (enterPlan a)) ∧
      Unchanged m a t.mem ∧
      Held e t ∧
      Result m a (t.reg 10).toNat t.mem := by
  obtain ⟨u1,s1,h1,p1,b1,k1,v1_13,v1_11,v1_14,v1_10,v1_15,v1_16,v1_17,v1_28⟩ := runEnter ha he orig h keep g10 g13 g7 g16 g17 g28
  have o1 : s1.mem = m := by rw [b1,orig]
  have pre : Progress m a s1.mem a.balances := by rw [o1];exact Lantern.Proofs.ProcessSlashings.begin he
  obtain ⟨u2,s2,h2,p2,b2,k2,status,res⟩ := paymentAll ha he ok pre (idx:=0) (Nat.zero_add _) h1 k1 v1_13 v1_11 v1_14 v1_10 v1_15 v1_16 v1_17 v1_28
  exact ⟨u2,s2,h2,p1.join (p2),b2,k2,by rw [status];exact res.result he en ok⟩

theorem forkAll (ha : admitted e m a) (he : Entry m a) (en : sufficient a) (ok : safe a)
    (orig : s.mem = m)
    (h : Ready e a.mode 192 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g13 : s.reg 13 = addr (a.out))
    (g7 : s.reg 7 = addr (field a))
    (g17 : s.reg 17 = addr (stake a))
    (g5 : s.reg 5 = addr (adjusted a)) :
    ∃ v t, Ready e a.mode (returnAt (payEnd a a.validators 0)) v t ∧
      Segment e u s v t (eventsLog e a (forkPlan a)) ∧
      Unchanged m a t.mem ∧
      Held e t ∧
      Result m a (t.reg 10).toNat t.mem := by
  unfold forkPlan
  obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_13,v1_7,v1_17,v1_28,v1_16⟩ := runFork ha he h keep g10 g13 g7 g17 g5
  by_cases c1 : modern a.fork = false
  · rw [ite_eq_left c1] at h1
    rw [ite_eq_left c1]
    have o1 : s1.mem = m := by rw [b1,orig]
    obtain ⟨u2,s2,h2,p2,b2,k2,res⟩ := enterAll ha he en ok o1 h1 k1 v1_10 v1_13 v1_7 (by simp only [rate,c1,Bool.false_eq_true,↓reduceIte];exact v1_16) (by simp only [divisor,c1,Bool.false_eq_true,↓reduceIte];exact v1_17) v1_28
    exact ⟨u2,s2,h2,p1.join (p2),b2,k2,res⟩
  rw [ite_eq_right c1] at h1
  rw [ite_eq_right c1]
  have later : modern a.fork = true := by simpa using c1
  obtain ⟨u2,s2,h2,p2,b2,k2,v2_10,v2_13,v2_7,v2_28,v2_16,v2_17⟩ := runRate ha he ok later h1 k1 v1_10 v1_13 v1_7 v1_17 v1_28 v1_16
  have o2 : s2.mem = m := by rw [b2,b1,orig]
  obtain ⟨u3,s3,h3,p3,b3,k3,res⟩ := enterAll ha he en ok o2 h2 k2 v2_10 v2_13 v2_7 (by simp only [rate,later,↓reduceIte];exact v2_16) (by simp only [divisor,later,↓reduceIte];exact v2_17) v2_28
  exact ⟨u3,s3,h3,p1.join (p2.join (p3)),b3,k3,res⟩

theorem multiplyAll (ha : admitted e m a) (he : Entry m a) (en : sufficient a)
    (activeOk : total a < 2^64) (small : raw a < 2^64)
    (orig : s.mem = m)
    (h : Ready e a.mode 168 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g13 : s.reg 13 = addr (a.out))
    (g7 : s.reg 7 = addr (field a))
    (g17 : s.reg 17 = addr (stake a))
    (g5 : s.reg 5 = addr (raw a)) :
    ∃ v t, Ready e a.mode (returnAt (scaledEnd a)) v t ∧
      Segment e u s v t (eventsLog e a (multiplyPlan a)) ∧
      Unchanged m a t.mem ∧
      Held e t ∧
      Result m a (t.reg 10).toNat t.mem := by
  unfold multiplyPlan scaledEnd
  obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_13,v1_7,v1_17,v1_5,v1_16⟩ := runMultiply ha he small h keep g10 g13 g7 g17 g5
  by_cases c1 : 2^64 ≤ scaled a
  · rw [ite_eq_left c1] at h1
    rw [ite_eq_left c1,ite_eq_left c1]
    have bad : ¬safe a := fun h => Nat.not_lt.mpr c1 h.2
    obtain ⟨u2,s2,h2,p2,b2,k2,v2_10⟩ := runInvalid ha he h1 k1 v1_13
    have o1 : s1.mem = m := by rw [b1,orig]
    rw [o1] at b2
    obtain ⟨fr,res⟩ := overflow he en bad b2
    exact ⟨u2,s2,h2,p1.join (p2),fr,k2,by rw [v2_10];exact res⟩
  rw [ite_eq_right c1] at h1
  rw [ite_eq_right c1,ite_eq_right c1]
  have ok : safe a := ⟨activeOk,by omega⟩
  obtain ⟨u2,s2,h2,p2,b2,k2,v2_10,v2_13,v2_7,v2_17,v2_5⟩ := runCap ha he ok h1 k1 v1_10 v1_13 v1_7 v1_17 v1_5 v1_16
  by_cases c2 : scaled a < stake a
  · rw [ite_eq_left c2] at h2
    rw [ite_eq_left c2]
    have o2 : s2.mem = m := by rw [b2,b1,orig]
    obtain ⟨u3,s3,h3,p3,b3,k3,res⟩ := forkAll ha he en ok o2 h2 k2 v2_10 v2_13 v2_7 v2_17 (by rw [adjusted,Nat.min_eq_left (Nat.le_of_lt c2)];exact v2_5)
    exact ⟨u3,s3,h3,p1.join (p2.join (p3)),b3,k3,res⟩
  rw [ite_eq_right c2] at h2
  rw [ite_eq_right c2]
  obtain ⟨u3,s3,h3,p3,b3,k3,v3_10,v3_13,v3_7,v3_17,v3_5⟩ := runLimit ha he h2 k2 v2_10 v2_13 v2_7 v2_17
  have o3 : s3.mem = m := by rw [b3,b2,b1,orig]
  obtain ⟨u4,s4,h4,p4,b4,k4,res⟩ := forkAll ha he en ok o3 h3 k3 v3_10 v3_13 v3_7 v3_17 (by rw [adjusted,Nat.min_eq_right (Nat.le_of_not_gt c2)];exact v3_5)
  exact ⟨u4,s4,h4,p1.join (p2.join (p3.join (p4))),b4,k4,res⟩

end Lantern.Proofs.RISCV64.ProcessSlashings
