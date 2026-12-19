import LanternProofs.ParticipationMatching
import LanternProofs.GetUnslashedParticipatingIndices
import LanternProofs.RISCV64.GetUnslashedParticipatingIndices.Logs

noncomputable section
namespace Lantern.Proofs.RISCV64.GetUnslashedParticipatingIndices

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.GetUnslashedParticipatingIndices
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.GetUnslashedParticipatingIndices

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero)
open Lantern.Reference.ForkDataRoot (Wrote)


variable {path : Tape}

theorem inspect (ha : admitted e m a) (he : Entry m a)
    (read : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s.mem) (hi : idx < a.validators)
    (h : Ready e a.preset 136 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (source a idx))
    (g11 : s.reg 11 = addr (atFlag a idx))
    (g12 : s.reg 12 = addr (a.epoch))
    (g13 : s.reg 13 = addr (a.bit))
    (g14 : s.reg 14 = addr (a.out))
    (g15 : s.reg 15 = addr (a.validators))
    (g16 : s.reg 16 = addr (idx))
    (g17 : s.reg 17 = addr (j)) :
    ∃ v t, Ready e a.preset (if picked m a idx then 176 else 192) v t ∧
      Segment e u s v t (eventsLog e a (check m a idx)) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (source a idx) ∧
      t.reg 11 = addr (atFlag a idx) ∧
      t.reg 12 = addr (a.epoch) ∧
      t.reg 13 = addr (a.bit) ∧
      t.reg 14 = addr (a.out) ∧
      t.reg 15 = addr (a.validators) ∧
      t.reg 16 = addr (idx) ∧
      t.reg 17 = addr (j) := by
  unfold check
  obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_11,v1_12,v1_13,v1_14,v1_15,v1_16,v1_17⟩ := runActivation ha he read hi h keep g10 g11 g12 g13 g14 g15 g16 g17
  by_cases c1 : a.epoch < activation m a idx
  · rw [ite_eq_left c1] at h1 ⊢
    have take : picked m a idx = false := by simp [picked,active,Nat.not_le.mpr c1]
    simp only [take,Bool.false_eq_true,↓reduceIte]
    exact ⟨u1,s1,h1,p1,by rw [b1],k1,v1_10,v1_11,v1_12,v1_13,v1_14,v1_15,v1_16,v1_17⟩
  rw [ite_eq_right c1] at h1 ⊢
  have read1 : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s1.mem := by rw [b1];exact read
  obtain ⟨u2,s2,h2,p2,b2,k2,v2_10,v2_11,v2_12,v2_13,v2_14,v2_15,v2_16,v2_17⟩ := runExitCheck ha he read1 hi h1 k1 v1_10 v1_11 v1_12 v1_13 v1_14 v1_15 v1_16 v1_17
  by_cases c2 : exitAt m a idx ≤ a.epoch
  · rw [ite_eq_left c2] at h2 ⊢
    have take : picked m a idx = false := by simp [picked,active,Nat.not_lt.mpr c2]
    simp only [take,Bool.false_eq_true,↓reduceIte]
    exact ⟨u2,s2,h2,p1.join (p2),by rw [b2,b1],k2,v2_10,v2_11,v2_12,v2_13,v2_14,v2_15,v2_16,v2_17⟩
  rw [ite_eq_right c2] at h2 ⊢
  have read2 : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s2.mem := by rw [b2,b1];exact read
  obtain ⟨u3,s3,h3,p3,b3,k3,v3_10,v3_11,v3_12,v3_13,v3_14,v3_15,v3_16,v3_17⟩ := runSlashed ha he read2 hi h2 k2 v2_10 v2_11 v2_12 v2_13 v2_14 v2_15 v2_16 v2_17
  by_cases c3 : slashed m a idx ≠ 0
  · rw [ite_eq_left c3] at h3 ⊢
    have take : picked m a idx = false := by simp [picked,eligible,c3]
    simp only [take,Bool.false_eq_true,↓reduceIte]
    exact ⟨u3,s3,h3,p1.join (p2.join (p3)),by rw [b3,b2,b1],k3,v3_10,v3_11,v3_12,v3_13,v3_14,v3_15,v3_16,v3_17⟩
  rw [ite_eq_right c3] at h3 ⊢
  have read3 : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s3.mem := by rw [b3,b2,b1];exact read
  obtain ⟨u4,s4,h4,p4,b4,k4,v4_10,v4_11,v4_12,v4_13,v4_14,v4_15,v4_16,v4_17⟩ := runFlag ha he read3 hi h3 k3 v3_10 v3_11 v3_12 v3_13 v3_14 v3_15 v3_16 v3_17
  by_cases c4 : ¬ ((flags m a idx >>> a.bit) &&& 1) = 1
  · rw [ite_eq_left c4] at h4
    have take : picked m a idx = false := by simp only [picked,active,eligible,Nat.le_of_not_lt c1,Nat.lt_of_not_ge c2,Classical.byContradiction c3,c4,decide_true,decide_false,Bool.and_true,Bool.and_false]
    simp only [take,Bool.false_eq_true,↓reduceIte]
    exact ⟨u4,s4,h4,p1.join (p2.join (p3.join (p4))),by rw [b4,b3,b2,b1],k4,v4_10,v4_11,v4_12,v4_13,v4_14,v4_15,v4_16,v4_17⟩
  rw [ite_eq_right c4] at h4
  have take : picked m a idx = true := by simp only [picked,active,eligible,Nat.le_of_not_lt c1,Nat.lt_of_not_ge c2,Classical.byContradiction c3,Classical.byContradiction c4,decide_true,decide_false,Bool.and_true,Bool.and_false]
  simp only [take,Bool.false_eq_true,↓reduceIte]
  exact ⟨u4,s4,h4,p1.join (p2.join (p3.join (p4))),by rw [b4,b3,b2,b1],k4,v4_10,v4_11,v4_12,v4_13,v4_14,v4_15,v4_16,v4_17⟩

end Lantern.Proofs.RISCV64.GetUnslashedParticipatingIndices
