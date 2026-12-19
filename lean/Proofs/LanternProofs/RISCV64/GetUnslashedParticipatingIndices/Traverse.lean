import LanternProofs.ParticipationMatching
import LanternProofs.GetUnslashedParticipatingIndices
import LanternProofs.RISCV64.GetUnslashedParticipatingIndices.Inspect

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

theorem traverseAll (ha : admitted e m a) (he : Entry m a) (room : extent a ≤ a.room)
    (read : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s.mem) (fuel : idx+n = a.validators) (le : j ≤ idx)
    (h : Ready e a.preset 132 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (source a idx))
    (g11 : s.reg 11 = addr (atFlag a idx))
    (g12 : s.reg 12 = addr (a.epoch))
    (g13 : s.reg 13 = addr (a.bit))
    (g14 : s.reg 14 = addr (a.out))
    (g15 : s.reg 15 = addr (a.validators))
    (g16 : s.reg 16 = addr (idx))
    (g17 : s.reg 17 = addr (j)) :
    ∃ v t, Ready e a.preset 216 v t ∧
      Segment e u s v t (eventsLog e a (scan m a n idx j)) ∧
      Filled a s.mem t.mem j (indices m a idx n) ∧
      Held e t ∧
      t.reg 10 = addr (0) := by
  have bound := he.validatorsLt
  induction n generalizing idx j u s with
  | zero =>
    obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_11,v1_12,v1_13,v1_14,v1_15,v1_16,v1_17⟩ := runTest ha he (by omega) h keep g10 g11 g12 g13 g14 g15 g16 g17
    rw [ite_eq_left (by omega)] at h1
    obtain ⟨u2,s2,h2,p2,b2,k2⟩ := runFinish ha he room (by omega) h1 k1 v1_14 v1_17
    obtain ⟨u3,s3,h3,p3,b3,k3,v3_10⟩ := runDone ha h2 k2
    rw [b1,← b3] at b2
    have empty : indices m a idx 0 = [] := by simp [indices]
    rw [empty,scan]
    exact ⟨u3,s3,h3,p1.join (p2.join (p3)),Filled.endList b2,k3,v3_10⟩
  | succ n ih =>
    obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_11,v1_12,v1_13,v1_14,v1_15,v1_16,v1_17⟩ := runTest ha he (by omega) h keep g10 g11 g12 g13 g14 g15 g16 g17
    have hi : idx < a.validators := by omega
    have hj : j < a.validators := by omega
    rw [ite_eq_right (by omega)] at h1
    have read1 : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s1.mem := by rw [b1];exact read
    obtain ⟨u2,s2,h2,p2,b2,k2,v2_10,v2_11,v2_12,v2_13,v2_14,v2_15,v2_16,v2_17⟩ := inspect ha he read1 hi h1 k1 v1_10 v1_11 v1_12 v1_13 v1_14 v1_15 v1_16 v1_17
    have read2 : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s2.mem := by rw [b2,b1];exact read
    rw [scan,indicesStep]
    by_cases yes : picked m a idx = true
    · rw [ite_eq_left yes] at h2
      simp only [yes,↓reduceIte,Bool.false_eq_true]
      obtain ⟨u3,s3,h3,p3,b3,k3,v3_10,v3_11,v3_12,v3_13,v3_14,v3_15,v3_16,v3_17⟩ := runEmit ha he hi room hj h2 k2 v2_10 v2_11 v2_12 v2_13 v2_14 v2_15 v2_16 v2_17
      obtain ⟨u4,s4,h4,p4,b4,k4,v4_10,v4_11,v4_12,v4_13,v4_14,v4_15,v4_16,v4_17⟩ := runBump ha he h3 k3 v3_10 v3_11 v3_12 v3_13 v3_14 v3_15 v3_16 v3_17
      obtain ⟨u5,s5,h5,p5,b5,k5,v5_10,v5_11,v5_12,v5_13,v5_14,v5_15,v5_16,v5_17⟩ := runNext ha he h4 k4 v4_10 v4_11 v4_12 v4_13 v4_14 v4_15 v4_16 v4_17
      have read5 : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s5.mem := by rw [b5,b4];exact read2.step (destSpan he room hj) b3
      obtain ⟨u6,s6,h6,p6,b6,k6,v6_10⟩ := ih (idx:=idx+1) (j:=j+1) read5 (by omega) (by omega) h5 k5 v5_10 v5_11 v5_12 v5_13 v5_14 v5_15 v5_16 v5_17
      rw [b5,b4] at b6
      rw [b2,b1] at b3
      rw [show eventsLog e a (.test :: _) = testLog e a ++ eventsLog e a _ from rfl,appLog]
      exact ⟨u6,s6,h6,p1.join (p2.join (p3.join (p4.join (p5.join (p6))))),Filled.cons he room hj hi b3 b6,k6,v6_10⟩
    · rw [ite_eq_right yes] at h2
      simp only [yes,↓reduceIte,Bool.false_eq_true]
      obtain ⟨u3,s3,h3,p3,b3,k3,v3_10,v3_11,v3_12,v3_13,v3_14,v3_15,v3_16,v3_17⟩ := runNext ha he h2 k2 v2_10 v2_11 v2_12 v2_13 v2_14 v2_15 v2_16 v2_17
      have read3 : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s3.mem := by rw [b3,b2,b1];exact read
      obtain ⟨u6,s6,h6,p6,b6,k6,v6_10⟩ := ih (idx:=idx+1) (j:=j) read3 (by omega) (by omega) h3 k3 v3_10 v3_11 v3_12 v3_13 v3_14 v3_15 v3_16 v3_17
      rw [b3,b2,b1] at b6
      rw [show eventsLog e a (.test :: _) = testLog e a ++ eventsLog e a _ from rfl,appLog]
      exact ⟨u6,s6,h6,p1.join (p2.join (p3.join (p6))),b6,k6,v6_10⟩

end Lantern.Proofs.RISCV64.GetUnslashedParticipatingIndices
