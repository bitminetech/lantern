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

theorem applyDebit (ha : admitted e m a) (he : Entry m a)
    (read : Progress m a s.mem xs) (hi : idx < a.validators) (good : valid a idx)
    (h : Ready e a.mode 328 u s)
    (keep : Held e s)
    (g13 : s.reg 13 = addr (a.out))
    (g11 : s.reg 11 = addr (record a idx))
    (g14 : s.reg 14 = addr (a.validators - idx))
    (g10 : s.reg 10 = addr (due a))
    (g15 : s.reg 15 = addr (cell a idx))
    (g16 : s.reg 16 = addr (rate a))
    (g17 : s.reg 17 = addr (divisor a))
    (g28 : s.reg 28 = addr (1000000000))
    (g5 : s.reg 5 = addr (penalty a idx)) :
    ∃ v t, Ready e a.mode 348 v t ∧
      Segment e u s v t (eventsLog e a (charge a idx xs)) ∧
      Progress m a t.mem (debit a idx xs) ∧
      Held e t ∧
      t.reg 13 = addr (a.out) ∧
      t.reg 11 = addr (record a idx) ∧
      t.reg 14 = addr (a.validators - idx) ∧
      t.reg 10 = addr (due a) ∧
      t.reg 15 = addr (cell a idx) ∧
      t.reg 16 = addr (rate a) ∧
      t.reg 17 = addr (divisor a) ∧
      t.reg 28 = addr (1000000000) := by
  obtain ⟨u1,s1,h1,p1,b1,k1,v1_13,v1_11,v1_14,v1_10,v1_15,v1_16,v1_17,v1_28,v1_5,v1_12⟩ := runBalance ha he (read.stored.2 idx hi) hi good h keep g13 g11 g14 g10 g15 g16 g17 g28 g5
  unfold charge
  by_cases c1 : penalty a idx ≤ bal xs idx
  · rw [ite_eq_left c1] at h1
    rw [ite_eq_left c1]
    have eq : min (bal xs idx) (penalty a idx) = penalty a idx := Nat.min_eq_right c1
    obtain ⟨u2,s2,h2,p2,b2,k2,v2_13,v2_11,v2_14,v2_10,v2_15,v2_16,v2_17,v2_28⟩ := runWrite ha he hi h1 k1 v1_13 v1_11 v1_14 v1_10 v1_15 v1_16 v1_17 v1_28 v1_12 (by rw [eq];exact v1_5)
    rw [b1] at b2
    exact ⟨u2,s2,h2,p1.join (p2),read.put he hi b2,k2,v2_13,v2_11,v2_14,v2_10,v2_15,v2_16,v2_17,v2_28⟩
  rw [ite_eq_right c1] at h1
  rw [ite_eq_right c1]
  obtain ⟨u2,s2,h2,p2,b2,k2,v2_13,v2_11,v2_14,v2_10,v2_15,v2_16,v2_17,v2_28,v2_12,v2_5⟩ := runClip ha he h1 k1 v1_13 v1_11 v1_14 v1_10 v1_15 v1_16 v1_17 v1_28 v1_12
  have eq : min (bal xs idx) (penalty a idx) = bal xs idx := Nat.min_eq_left (by omega)
  obtain ⟨u3,s3,h3,p3,b3,k3,v3_13,v3_11,v3_14,v3_10,v3_15,v3_16,v3_17,v3_28⟩ := runWrite ha he hi h2 k2 v2_13 v2_11 v2_14 v2_10 v2_15 v2_16 v2_17 v2_28 v2_12 (by rw [eq];exact v2_5)
  rw [b2,b1] at b3
  exact ⟨u3,s3,h3,p1.join (p2.join (p3)),read.put he hi b3,k3,v3_13,v3_11,v3_14,v3_10,v3_15,v3_16,v3_17,v3_28⟩

end Lantern.Proofs.RISCV64.ProcessSlashings
