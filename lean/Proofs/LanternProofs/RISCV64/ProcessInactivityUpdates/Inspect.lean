import LanternProofs.InactivitySchedule
import LanternProofs.InactivityFold
import LanternProofs.RISCV64.ProcessInactivityUpdates.Logs

noncomputable section
namespace Lantern.Proofs.RISCV64.ProcessInactivityUpdates

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ProcessInactivityUpdates
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.ProcessInactivityUpdates

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)
open EthLib.Consensus (hasFlag)

variable {path : Tape}

theorem inspect (ha : admitted e m a) (he : Entry m a)
    (read : Progress m a s.mem idx) (hi : idx < a.validators)
    (h : Ready e a.preset 136 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (source a idx))
    (g11 : s.reg 11 = addr (biasPtr a))
    (g12 : s.reg 12 = addr (recovery a))
    (g13 : s.reg 13 = addr (a.out))
    (g14 : s.reg 14 = addr (current a))
    (g15 : s.reg 15 = addr (atFlag a idx))
    (g16 : s.reg 16 = addr (dest a idx))
    (g17 : s.reg 17 = addr (a.validators - idx)) :
    ∃ v t, Ready e a.preset (if eligible a idx then (if hit a idx then 172 else 204) else 252) v t ∧
      Segment e u s v t (eventsLog e a (check a idx)) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (source a idx) ∧
      t.reg 11 = addr (biasPtr a) ∧
      t.reg 12 = addr (recovery a) ∧
      t.reg 13 = addr (a.out) ∧
      t.reg 14 = addr (current a) ∧
      t.reg 15 = addr (atFlag a idx) ∧
      t.reg 16 = addr (dest a idx) ∧
      t.reg 17 = addr (a.validators - idx) := by
  obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_11,v1_12,v1_13,v1_14,v1_15,v1_16,v1_17⟩ := runActivation ha he read hi h keep g10 g11 g12 g13 g14 g15 g16 g17
  by_cases c1 : current a ≤ activation a idx
  · rw [ite_eq_left c1] at h1
    have read1 : Progress m a s1.mem idx := by rw [b1];exact read
    obtain ⟨u2,s2,h2,p2,b2,k2,v2_10,v2_11,v2_12,v2_13,v2_14,v2_15,v2_16,v2_17⟩ := runInactive ha he read1 hi h1 k1 v1_10 v1_11 v1_12 v1_13 v1_14 v1_15 v1_16 v1_17
    by_cases c2 : slashed a idx = false
    · rw [ite_eq_left c2] at h2
      simp [check,retired,eligible,hit,active,c1,Nat.not_lt.mpr c1,c2]
      exact ⟨u2,s2,h2,p1.join (p2),by rw [b2,b1],k2,v2_10,v2_11,v2_12,v2_13,v2_14,v2_15,v2_16,v2_17⟩
    rw [ite_eq_right c2] at h2
    have read2 : Progress m a s2.mem idx := by rw [b2,b1];exact read
    obtain ⟨u3,s3,h3,p3,b3,k3,v3_10,v3_11,v3_12,v3_13,v3_14,v3_15,v3_16,v3_17⟩ := runWithdraw ha he read2 hi h2 k2 v2_10 v2_11 v2_12 v2_13 v2_14 v2_15 v2_16 v2_17
    by_cases c3 : withdraw a idx ≤ current a
    · rw [ite_eq_left c3] at h3
      simp [check,retired,eligible,hit,active,c1,Nat.not_lt.mpr c1,show slashed a idx = true by simpa using c2,Nat.not_lt.mpr c3]
      exact ⟨u3,s3,h3,p1.join (p2.join (p3)),by rw [b3,b2,b1],k3,v3_10,v3_11,v3_12,v3_13,v3_14,v3_15,v3_16,v3_17⟩
    rw [ite_eq_right c3] at h3
    simp [check,retired,eligible,hit,active,c1,Nat.not_lt.mpr c1,show slashed a idx = true by simpa using c2,Nat.lt_of_not_ge c3]
    exact ⟨u3,s3,h3,p1.join (p2.join (p3)),by rw [b3,b2,b1],k3,v3_10,v3_11,v3_12,v3_13,v3_14,v3_15,v3_16,v3_17⟩
  rw [ite_eq_right c1] at h1
  have read1 : Progress m a s1.mem idx := by rw [b1];exact read
  obtain ⟨u2,s2,h2,p2,b2,k2,v2_10,v2_11,v2_12,v2_13,v2_14,v2_15,v2_16,v2_17⟩ := runExitCheck ha he read1 hi h1 k1 v1_10 v1_11 v1_12 v1_13 v1_14 v1_15 v1_16 v1_17
  by_cases c2 : exitAt a idx < current a
  · rw [ite_eq_left c2] at h2
    have read2 : Progress m a s2.mem idx := by rw [b2,b1];exact read
    obtain ⟨u3,s3,h3,p3,b3,k3,v3_10,v3_11,v3_12,v3_13,v3_14,v3_15,v3_16,v3_17⟩ := runInactive ha he read2 hi h2 k2 v2_10 v2_11 v2_12 v2_13 v2_14 v2_15 v2_16 v2_17
    by_cases c3 : slashed a idx = false
    · rw [ite_eq_left c3] at h3
      simp [check,retired,eligible,hit,active,c1,c2,Nat.not_le.mpr c2,c3]
      exact ⟨u3,s3,h3,p1.join (p2.join (p3)),by rw [b3,b2,b1],k3,v3_10,v3_11,v3_12,v3_13,v3_14,v3_15,v3_16,v3_17⟩
    rw [ite_eq_right c3] at h3
    have read3 : Progress m a s3.mem idx := by rw [b3,b2,b1];exact read
    obtain ⟨u4,s4,h4,p4,b4,k4,v4_10,v4_11,v4_12,v4_13,v4_14,v4_15,v4_16,v4_17⟩ := runWithdraw ha he read3 hi h3 k3 v3_10 v3_11 v3_12 v3_13 v3_14 v3_15 v3_16 v3_17
    by_cases c4 : withdraw a idx ≤ current a
    · rw [ite_eq_left c4] at h4
      simp [check,retired,eligible,hit,active,c1,c2,Nat.not_le.mpr c2,show slashed a idx = true by simpa using c3,Nat.not_lt.mpr c4]
      exact ⟨u4,s4,h4,p1.join (p2.join (p3.join (p4))),by rw [b4,b3,b2,b1],k4,v4_10,v4_11,v4_12,v4_13,v4_14,v4_15,v4_16,v4_17⟩
    rw [ite_eq_right c4] at h4
    simp [check,retired,eligible,hit,active,c1,c2,Nat.not_le.mpr c2,show slashed a idx = true by simpa using c3,Nat.lt_of_not_ge c4]
    exact ⟨u4,s4,h4,p1.join (p2.join (p3.join (p4))),by rw [b4,b3,b2,b1],k4,v4_10,v4_11,v4_12,v4_13,v4_14,v4_15,v4_16,v4_17⟩
  rw [ite_eq_right c2] at h2
  have read2 : Progress m a s2.mem idx := by rw [b2,b1];exact read
  obtain ⟨u3,s3,h3,p3,b3,k3,v3_10,v3_11,v3_12,v3_13,v3_14,v3_15,v3_16,v3_17⟩ := runSlashed ha he read2 hi h2 k2 v2_10 v2_11 v2_12 v2_13 v2_14 v2_15 v2_16 v2_17
  by_cases c3 : slashed a idx = true
  · rw [ite_eq_left c3] at h3
    simp [check,retired,eligible,hit,active,c1,c2,Nat.lt_of_not_ge c1,Nat.le_of_not_lt c2,c3]
    exact ⟨u3,s3,h3,p1.join (p2.join (p3)),by rw [b3,b2,b1],k3,v3_10,v3_11,v3_12,v3_13,v3_14,v3_15,v3_16,v3_17⟩
  rw [ite_eq_right c3] at h3
  have read3 : Progress m a s3.mem idx := by rw [b3,b2,b1];exact read
  obtain ⟨u4,s4,h4,p4,b4,k4,v4_10,v4_11,v4_12,v4_13,v4_14,v4_15,v4_16,v4_17⟩ := runFlag ha he read3 hi h3 k3 v3_10 v3_11 v3_12 v3_13 v3_14 v3_15 v3_16 v3_17
  by_cases c4 : hasFlag (a.flags idx) 1 = false
  · rw [ite_eq_left c4] at h4
    simp [check,retired,eligible,hit,active,c1,c2,Nat.lt_of_not_ge c1,Nat.le_of_not_lt c2,show slashed a idx = false by simpa using c3,c4]
    exact ⟨u4,s4,h4,p1.join (p2.join (p3.join (p4))),by rw [b4,b3,b2,b1],k4,v4_10,v4_11,v4_12,v4_13,v4_14,v4_15,v4_16,v4_17⟩
  rw [ite_eq_right c4] at h4
  simp [check,retired,eligible,hit,active,c1,c2,Nat.lt_of_not_ge c1,Nat.le_of_not_lt c2,show slashed a idx = false by simpa using c3,show hasFlag (a.flags idx) 1 = true by simpa using c4]
  exact ⟨u4,s4,h4,p1.join (p2.join (p3.join (p4))),by rw [b4,b3,b2,b1],k4,v4_10,v4_11,v4_12,v4_13,v4_14,v4_15,v4_16,v4_17⟩

end Lantern.Proofs.RISCV64.ProcessInactivityUpdates
