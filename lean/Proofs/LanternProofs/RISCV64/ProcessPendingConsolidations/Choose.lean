import LanternProofs.ConsolidationsSchedule
import LanternProofs.ConsolidationsFold
import LanternProofs.RISCV64.ProcessPendingConsolidations.Logs

noncomputable section
namespace Lantern.Proofs.RISCV64.ProcessPendingConsolidations

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ProcessPendingConsolidations
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.ProcessPendingConsolidations

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Mode}


variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)

variable {xs : Array UInt64}

variable {path : Tape}

theorem chooseAmount (ha : admitted e m a) (he : Entry m a)
    (read : Progress m a s.mem xs) (hi : idx < a.count)
    (h : Ready e a.mode 96 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (ticket a idx))
    (g12 : s.reg 12 = addr (a.count - idx))
    (g13 : s.reg 13 = addr (a.out))
    (g14 : s.reg 14 = addr (following a))
    (g28 : s.reg 28 = addr (queueField a))
    (g7 : s.reg 7 = addr (field a))
    (g17 : s.reg 17 = addr (src a idx))
    (g5 : s.reg 5 = addr (record a (src a idx)))
    (g15 : s.reg 15 = addr (dst a idx)) :
    ∃ v t, Ready e a.mode 136 v t ∧
      Segment e u s v t (eventsLog e a (Lantern.Proofs.ProcessPendingConsolidations.choose a idx xs)) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 11 = addr (ticket a idx) ∧
      t.reg 12 = addr (a.count - idx) ∧
      t.reg 13 = addr (a.out) ∧
      t.reg 14 = addr (following a) ∧
      t.reg 28 = addr (queueField a) ∧
      t.reg 7 = addr (field a) ∧
      t.reg 17 = addr (cell a (src a idx)) ∧
      t.reg 15 = addr (cell a (dst a idx)) ∧
      t.reg 5 = addr (moved a idx xs) := by
  obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_11,v1_12,v1_13,v1_14,v1_28,v1_7,v1_17,v1_15,v1_16,v1_5⟩ := runAmount ha he read hi h keep g10 g11 g12 g13 g14 g28 g7 g17 g5 g15
  unfold Lantern.Proofs.ProcessPendingConsolidations.choose
  by_cases c1 : effective a idx ≤ bal xs (src a idx)
  · rw [ite_eq_left c1] at h1
    rw [ite_eq_left c1,moved,Nat.min_eq_right c1]
    exact ⟨u1,s1,h1,p1,by rw [b1],k1,v1_10,v1_11,v1_12,v1_13,v1_14,v1_28,v1_7,v1_17,v1_15,v1_5⟩
  rw [ite_eq_right c1] at h1
  obtain ⟨u2,s2,h2,p2,b2,k2,v2_10,v2_11,v2_12,v2_13,v2_14,v2_28,v2_7,v2_17,v2_15,v2_16,v2_5⟩ := runLower ha he h1 k1 v1_10 v1_11 v1_12 v1_13 v1_14 v1_28 v1_7 v1_17 v1_15 v1_16 v1_5
  rw [ite_eq_right c1,moved,Nat.min_eq_left (by omega)]
  exact ⟨u2,s2,h2,p1.join (p2),by rw [b2,b1],k2,v2_10,v2_11,v2_12,v2_13,v2_14,v2_28,v2_7,v2_17,v2_15,v2_5⟩

end Lantern.Proofs.RISCV64.ProcessPendingConsolidations
