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

theorem calculate (ha : admitted e m a) (he : Entry m a)
    (read : Progress m a s.mem xs) (hi : idx < a.validators) (ok : safe a)
    (h : Ready e a.mode 288 u s)
    (keep : Held e s)
    (g13 : s.reg 13 = addr (a.out))
    (g11 : s.reg 11 = addr (record a idx))
    (g14 : s.reg 14 = addr (a.validators - idx))
    (g10 : s.reg 10 = addr (due a))
    (g15 : s.reg 15 = addr (cell a idx))
    (g16 : s.reg 16 = addr (rate a))
    (g17 : s.reg 17 = addr (divisor a))
    (g28 : s.reg 28 = addr (1000000000)) :
    ∃ v t, Ready e a.mode (if valid a idx then 328 else 376) v t ∧
      Segment e u s v t (eventsLog e a (cost a idx)) ∧
      Progress m a t.mem xs ∧
      Held e t ∧
      t.reg 13 = addr (a.out) ∧
      t.reg 11 = addr (record a idx) ∧
      t.reg 14 = addr (a.validators - idx) ∧
      t.reg 10 = addr (due a) ∧
      t.reg 15 = addr (cell a idx) ∧
      t.reg 16 = addr (rate a) ∧
      t.reg 17 = addr (divisor a) ∧
      t.reg 28 = addr (1000000000) ∧
      (valid a idx → t.reg 5 = addr (penalty a idx)) := by
  obtain ⟨u1,s1,h1,p1,b1,k1,v1_13,v1_11,v1_14,v1_10,v1_15,v1_16,v1_17,v1_28,v1_5⟩ := runProduct ha he ((read.read he hi (off:=80) (by decide) (by decide)).trans (effectiveRead he idx hi)) hi ok h keep g13 g11 g14 g10 g15 g16 g17 g28
  unfold cost
  by_cases c1 : 2^64 ≤ product a idx
  · rw [ite_eq_left c1] at h1
    rw [ite_eq_left c1]
    have bad : ¬valid a idx := by unfold valid;omega
    rw [ite_eq_right bad]
    have read1 : Progress m a s1.mem xs := by rw [b1];exact read
    exact ⟨u1,s1,h1,p1,read1,k1,v1_13,v1_11,v1_14,v1_10,v1_15,v1_16,v1_17,v1_28,fun h => False.elim (bad h)⟩
  rw [ite_eq_right c1] at h1
  rw [ite_eq_right c1]
  have fit : product a idx < 2^64 := by omega
  obtain ⟨u2,s2,h2,p2,b2,k2,v2_13,v2_11,v2_14,v2_10,v2_15,v2_16,v2_17,v2_28,v2_5⟩ := runForked ha he ok h1 k1 v1_13 v1_11 v1_14 v1_10 v1_15 v1_16 v1_17 v1_28 v1_5
  by_cases c2 : modern a.fork = true
  · rw [ite_eq_left c2] at h2
    rw [ite_eq_left c2]
    have eq : penalty a idx = product a idx := ite_eq_left c2
    have good : valid a idx := ⟨fit,by rw [eq];exact fit⟩
    rw [ite_eq_left good]
    have read2 : Progress m a s2.mem xs := by rw [b2,b1];exact read
    rw [← eq] at v2_5
    exact ⟨u2,s2,h2,p1.join (p2),read2,k2,v2_13,v2_11,v2_14,v2_10,v2_15,v2_16,v2_17,v2_28,fun _ => v2_5⟩
  rw [ite_eq_right c2] at h2
  rw [ite_eq_right c2]
  obtain ⟨u3,s3,h3,p3,b3,k3,v3_13,v3_11,v3_14,v3_10,v3_15,v3_16,v3_17,v3_28,v3_5⟩ := runOlder ha he ok fit c2 h2 k2 v2_13 v2_11 v2_14 v2_10 v2_15 v2_16 v2_17 v2_28 v2_5
  by_cases c3 : 2^64 ≤ penalty a idx
  · rw [ite_eq_left c3] at h3
    rw [ite_eq_left c3]
    have bad : ¬valid a idx := by unfold valid;omega
    rw [ite_eq_right bad]
    have read3 : Progress m a s3.mem xs := by rw [b3,b2,b1];exact read
    exact ⟨u3,s3,h3,p1.join (p2.join (p3)),read3,k3,v3_13,v3_11,v3_14,v3_10,v3_15,v3_16,v3_17,v3_28,fun h => False.elim (bad h)⟩
  rw [ite_eq_right c3] at h3
  rw [ite_eq_right c3]
  have good : valid a idx := ⟨fit,by omega⟩
  obtain ⟨u4,s4,h4,p4,b4,k4,v4_13,v4_11,v4_14,v4_10,v4_15,v4_16,v4_17,v4_28,v4_5⟩ := runExtra ha he ok fit c2 h3 k3 v3_13 v3_11 v3_14 v3_10 v3_15 v3_16 v3_17 v3_28 v3_5
  rw [ite_eq_left good]
  have read4 : Progress m a s4.mem xs := by rw [b4,b3,b2,b1];exact read
  exact ⟨u4,s4,h4,p1.join (p2.join (p3.join (p4))),read4,k4,v4_13,v4_11,v4_14,v4_10,v4_15,v4_16,v4_17,v4_28,fun _ => v4_5⟩

end Lantern.Proofs.RISCV64.ProcessSlashings
