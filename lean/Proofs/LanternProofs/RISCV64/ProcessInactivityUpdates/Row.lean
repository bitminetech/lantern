import LanternProofs.RISCV64.ProcessInactivityUpdates.Inspect
import LanternProofs.InactivitySchedule
import LanternProofs.InactivityFold
import LanternProofs.RISCV64.ProcessInactivityUpdates.Adjust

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

theorem doRow (ha : admitted e m a) (he : Entry m a)
    (read : Progress m a s.mem idx) (hi : idx < a.validators) (nz : current a ≠ 0)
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
    ∃ v t, Ready e a.preset (if bad a idx then 292 else 252) v t ∧
      Segment e u s v t (eventsLog e a (check a idx ++ visit a idx)) ∧
      Progress m a t.mem (if bad a idx then idx else idx+1) ∧
      Held e t ∧
      t.reg 10 = addr (source a idx) ∧
      t.reg 11 = addr (biasPtr a) ∧
      t.reg 12 = addr (recovery a) ∧
      t.reg 13 = addr (a.out) ∧
      t.reg 14 = addr (current a) ∧
      t.reg 15 = addr (atFlag a idx) ∧
      t.reg 16 = addr (dest a idx) ∧
      t.reg 17 = addr (a.validators - idx) := by
  obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_11,v1_12,v1_13,v1_14,v1_15,v1_16,v1_17⟩ := inspect ha he read hi h keep g10 g11 g12 g13 g14 g15 g16 g17
  have read1 : Progress m a s1.mem idx := by rw [b1];exact read
  unfold visit
  by_cases el : eligible a idx = true
  · rw [ite_eq_left el] at h1 ⊢
    obtain ⟨u2,s2,h2,p2,b2,k2,v2_10,v2_11,v2_12,v2_13,v2_14,v2_15,v2_16,v2_17,score⟩ := adjust ha he read1 hi el h1 k1 v1_10 v1_11 v1_12 v1_13 v1_14 v1_15 v1_16 v1_17
    by_cases err : bad a idx
    · simp only [ite_eq_left err,List.append_nil,appLog] at h2 ⊢
      have read2 : Progress m a s2.mem idx := by rw [b2,b1];exact read
      exact ⟨u2,s2,h2,p1.join (p2),read2,k2,v2_10,v2_11,v2_12,v2_13,v2_14,v2_15,v2_16,v2_17⟩
    simp only [ite_eq_right err,appLog] at h2 ⊢
    have lim : scored a idx < 2^64 := Nat.lt_of_not_ge (fun large => err ⟨el,.inr large⟩)
    have eq : updated a idx = scored a idx - recovery a := by simp [updated,nz,el]
    have small : updated a idx < 2^64 := by omega
    obtain ⟨u3,s3,h3,p3,b3,k3,v3_10,v3_11,v3_12,v3_13,v3_14,v3_15,v3_16,v3_17,v3_5⟩ := runRecover ha he lim h2 k2 v2_10 v2_11 v2_12 v2_13 v2_14 v2_15 v2_16 v2_17 (score err)
    unfold writeScore
    by_cases ge : recovery a ≤ scored a idx
    · rw [ite_eq_left ge] at h3 ⊢
      obtain ⟨u4,s4,h4,p4,b4,k4,v4_10,v4_11,v4_12,v4_13,v4_14,v4_15,v4_16,v4_17,v4_5⟩ := runSub ha he ge h3 k3 v3_10 v3_11 v3_12 v3_13 v3_14 v3_15 v3_16 v3_17 v3_5
      have val : s4.reg 5 = addr (updated a idx) := by rw [v4_5,eq]
      obtain ⟨u5,s5,h5,p5,b5,k5,v5_10,v5_11,v5_12,v5_13,v5_14,v5_15,v5_16,v5_17⟩ := runStore ha he hi small h4 k4 v4_10 v4_11 v4_12 v4_13 v4_14 v4_15 v4_16 v4_17 val
      rw [b4,b3,b2] at b5
      exact ⟨u5,s5,h5,p1.join (p2.join (p3.join (p4.join (p5)))),read1.push he hi b5,k5,v5_10,v5_11,v5_12,v5_13,v5_14,v5_15,v5_16,v5_17⟩
    · rw [ite_eq_right ge] at h3 ⊢
      obtain ⟨u4,s4,h4,p4,b4,k4,v4_10,v4_11,v4_12,v4_13,v4_14,v4_15,v4_16,v4_17,v4_5⟩ := runClamp ha he h3 k3 v3_10 v3_11 v3_12 v3_13 v3_14 v3_15 v3_16 v3_17
      have val : s4.reg 5 = addr (updated a idx) := by rw [v4_5,eq,Nat.sub_eq_zero_of_le (by omega)]
      obtain ⟨u5,s5,h5,p5,b5,k5,v5_10,v5_11,v5_12,v5_13,v5_14,v5_15,v5_16,v5_17⟩ := runStore ha he hi small h4 k4 v4_10 v4_11 v4_12 v4_13 v4_14 v4_15 v4_16 v4_17 val
      rw [b4,b3,b2] at b5
      exact ⟨u5,s5,h5,p1.join (p2.join (p3.join (p4.join (p5)))),read1.push he hi b5,k5,v5_10,v5_11,v5_12,v5_13,v5_14,v5_15,v5_16,v5_17⟩
  have ok : ¬bad a idx := fun h => el h.1
  simp only [ite_eq_right el,ite_eq_right ok,List.append_nil] at h1 ⊢
  exact ⟨u1,s1,h1,p1,read1.skip (by simpa using el),k1,v1_10,v1_11,v1_12,v1_13,v1_14,v1_15,v1_16,v1_17⟩

end Lantern.Proofs.RISCV64.ProcessInactivityUpdates
