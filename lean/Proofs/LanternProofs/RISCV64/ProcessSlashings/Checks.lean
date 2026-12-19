import LanternProofs.SlashingPenaltySchedule
import LanternProofs.RISCV64.ProcessSlashings.Logs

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

theorem checkDue (ha : admitted e m a) (he : Entry m a)
    (read : Progress m a s.mem xs) (hi : idx < a.validators)
    (h : Ready e a.mode 268 u s)
    (keep : Held e s)
    (g13 : s.reg 13 = addr (a.out))
    (g11 : s.reg 11 = addr (record a idx))
    (g14 : s.reg 14 = addr (a.validators - idx))
    (g10 : s.reg 10 = addr (due a))
    (g15 : s.reg 15 = addr (cell a idx))
    (g16 : s.reg 16 = addr (rate a))
    (g17 : s.reg 17 = addr (divisor a))
    (g28 : s.reg 28 = addr (1000000000)) :
    ∃ v t, Ready e a.mode (if selected a idx then 288 else 348) v t ∧
      Segment e u s v t (eventsLog e a (checks a idx)) ∧
      Progress m a t.mem xs ∧
      Held e t ∧
      t.reg 13 = addr (a.out) ∧
      t.reg 11 = addr (record a idx) ∧
      t.reg 14 = addr (a.validators - idx) ∧
      t.reg 10 = addr (due a) ∧
      t.reg 15 = addr (cell a idx) ∧
      t.reg 16 = addr (rate a) ∧
      t.reg 17 = addr (divisor a) ∧
      t.reg 28 = addr (1000000000) := by
  obtain ⟨u1,s1,h1,p1,b1,k1,v1_13,v1_11,v1_14,v1_10,v1_15,v1_16,v1_17,v1_28⟩ := runFlag ha he (read.read he hi (off:=88) (by decide) (by decide)) hi h keep g13 g11 g14 g10 g15 g16 g17 g28
  unfold checks
  by_cases c1 : slashed a idx = false
  · rw [ite_eq_left c1] at h1
    rw [ite_eq_left c1]
    rw [show selected a idx = false by simp [selected,c1]]
    have read1 : Progress m a s1.mem xs := by rw [b1];exact read
    exact ⟨u1,s1,h1,p1,read1,k1,v1_13,v1_11,v1_14,v1_10,v1_15,v1_16,v1_17,v1_28⟩
  rw [ite_eq_right c1] at h1
  rw [ite_eq_right c1]
  have read1 : Progress m a s1.mem xs := by rw [b1];exact read
  obtain ⟨u2,s2,h2,p2,b2,k2,v2_13,v2_11,v2_14,v2_10,v2_15,v2_16,v2_17,v2_28⟩ := runDue ha he ((read1.read he hi (off:=120) (by decide) (by decide)).trans (withdrawRead he idx hi)) hi h1 k1 v1_13 v1_11 v1_14 v1_10 v1_15 v1_16 v1_17 v1_28
  by_cases c2 : withdraw a idx ≠ due a
  · rw [ite_eq_left c2] at h2
    rw [show selected a idx = false by simp [selected,c1,c2]]
    have read2 : Progress m a s2.mem xs := by rw [b2,b1];exact read
    exact ⟨u2,s2,h2,p1.join (p2),read2,k2,v2_13,v2_11,v2_14,v2_10,v2_15,v2_16,v2_17,v2_28⟩
  rw [ite_eq_right c2] at h2
  rw [show selected a idx = true by simp [selected,c1,show withdraw a idx = due a by omega]]
  have read2 : Progress m a s2.mem xs := by rw [b2,b1];exact read
  exact ⟨u2,s2,h2,p1.join (p2),read2,k2,v2_13,v2_11,v2_14,v2_10,v2_15,v2_16,v2_17,v2_28⟩

end Lantern.Proofs.RISCV64.ProcessSlashings
