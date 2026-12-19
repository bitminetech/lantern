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

theorem adjust (ha : admitted e m a) (he : Entry m a)
    (read : Progress m a s.mem idx) (hi : idx < a.validators) (el : eligible a idx = true)
    (h : Ready e a.preset (if hit a idx then 172 else 204) u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (source a idx))
    (g11 : s.reg 11 = addr (biasPtr a))
    (g12 : s.reg 12 = addr (recovery a))
    (g13 : s.reg 13 = addr (a.out))
    (g14 : s.reg 14 = addr (current a))
    (g15 : s.reg 15 = addr (atFlag a idx))
    (g16 : s.reg 16 = addr (dest a idx))
    (g17 : s.reg 17 = addr (a.validators - idx)) :
    ∃ v t, Ready e a.preset (if bad a idx then 292 else 232) v t ∧
      Segment e u s v t (eventsLog e a (changeScore a idx)) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (source a idx) ∧
      t.reg 11 = addr (biasPtr a) ∧
      t.reg 12 = addr (recovery a) ∧
      t.reg 13 = addr (a.out) ∧
      t.reg 14 = addr (current a) ∧
      t.reg 15 = addr (atFlag a idx) ∧
      t.reg 16 = addr (dest a idx) ∧
      t.reg 17 = addr (a.validators - idx) ∧
      (¬bad a idx → t.reg 5 = addr (scored a idx)) := by
  by_cases yes : hit a idx = true
  · rw [ite_eq_left yes] at h
    unfold changeScore
    rw [ite_eq_left yes]
    obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_11,v1_12,v1_13,v1_14,v1_15,v1_16,v1_17,v1_5⟩ := runHit ha he read hi h keep g10 g11 g12 g13 g14 g15 g16 g17
    have dec : scored a idx = (a.scores idx).toNat-1 := by rw [scored,ite_eq_left yes]
    have test : bad a idx ↔ biasPtr a = 0 := by
      rw [bad,ptrFail,dec]
      have := (a.scores idx).toNat_lt
      exact ⟨fun h => h.2.resolve_right (by omega),fun h => ⟨el,.inl h⟩⟩
    by_cases c1 : (a.scores idx).toNat = 0
    · rw [ite_eq_left c1] at h1
      rw [ite_eq_left c1]
      obtain ⟨u2,s2,h2,p2,b2,k2,v2_10,v2_11,v2_12,v2_13,v2_14,v2_15,v2_16,v2_17,v2_5⟩ := runCheckHit ha he h1 k1 v1_10 v1_11 v1_12 v1_13 v1_14 v1_15 v1_16 v1_17 v1_5
      have ht : Ready e a.preset (if bad a idx then 292 else 232) u2 s2 := by simp only [test];exact h2
      exact ⟨u2,s2,ht,p1.join (p2),by rw [b2,b1],k2,v2_10,v2_11,v2_12,v2_13,v2_14,v2_15,v2_16,v2_17,by intro _;rw [dec,v2_5,c1]⟩
    rw [ite_eq_right c1] at h1
    rw [ite_eq_right c1]
    obtain ⟨u2,s2,h2,p2,b2,k2,v2_10,v2_11,v2_12,v2_13,v2_14,v2_15,v2_16,v2_17,v2_5⟩ := runDec ha he c1 h1 k1 v1_10 v1_11 v1_12 v1_13 v1_14 v1_15 v1_16 v1_17 v1_5
    obtain ⟨u3,s3,h3,p3,b3,k3,v3_10,v3_11,v3_12,v3_13,v3_14,v3_15,v3_16,v3_17,v3_5⟩ := runCheckHit ha he h2 k2 v2_10 v2_11 v2_12 v2_13 v2_14 v2_15 v2_16 v2_17 v2_5
    have ht : Ready e a.preset (if bad a idx then 292 else 232) u3 s3 := by simp only [test];exact h3
    exact ⟨u3,s3,ht,p1.join (p2.join (p3)),by rw [b3,b2,b1],k3,v3_10,v3_11,v3_12,v3_13,v3_14,v3_15,v3_16,v3_17,by intro _;rw [dec,v3_5]⟩
  rw [ite_eq_right yes] at h
  unfold changeScore
  rw [ite_eq_right yes]
  obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_11,v1_12,v1_13,v1_14,v1_15,v1_16,v1_17⟩ := runMiss ha he h keep g10 g11 g12 g13 g14 g15 g16 g17
  have sum : scored a idx = (a.scores idx).toNat+a.bias.toNat := by rw [scored,ite_eq_right yes]
  by_cases c1 : biasPtr a = 0
  · rw [ite_eq_left c1] at h1
    have err : bad a idx := ⟨el,.inl (ptrFail.mp c1)⟩
    rw [ite_eq_left err,ite_eq_left c1]
    exact ⟨u1,s1,h1,p1,by rw [b1],k1,v1_10,v1_11,v1_12,v1_13,v1_14,v1_15,v1_16,v1_17,fun no => (no err).elim⟩
  rw [ite_eq_right c1] at h1
  rw [ite_eq_right c1,sum]
  have read1 : Progress m a s1.mem idx := by rw [b1];exact read
  obtain ⟨u2,s2,h2,p2,b2,k2,v2_10,v2_11,v2_12,v2_13,v2_14,v2_15,v2_16,v2_17,v2_5⟩ := runAdd ha he read1 hi c1 h1 k1 v1_10 v1_11 v1_12 v1_13 v1_14 v1_15 v1_16 v1_17
  by_cases c2 : 2^64 ≤ (a.scores idx).toNat+a.bias.toNat
  · rw [ite_eq_left c2] at h2
    have err : bad a idx := ⟨el,.inr (by rw [sum];exact c2)⟩
    rw [ite_eq_left err,ite_eq_left c2]
    exact ⟨u2,s2,h2,p1.join (p2),by rw [b2,b1],k2,v2_10,v2_11,v2_12,v2_13,v2_14,v2_15,v2_16,v2_17,fun no => (no err).elim⟩
  rw [ite_eq_right c2] at h2
  have ok : ¬bad a idx := by rw [bad,sum,← ptrFail];exact fun h => h.2.elim c1 c2
  rw [ite_eq_right ok,ite_eq_right c2]
  obtain ⟨u3,s3,h3,p3,b3,k3,v3_10,v3_11,v3_12,v3_13,v3_14,v3_15,v3_16,v3_17,v3_5⟩ := runAdvance ha he h2 k2 v2_10 v2_11 v2_12 v2_13 v2_14 v2_15 v2_16 v2_17 v2_5
  exact ⟨u3,s3,h3,p1.join (p2.join (p3)),by rw [b3,b2,b1],k3,v3_10,v3_11,v3_12,v3_13,v3_14,v3_15,v3_16,v3_17,fun _ => v3_5⟩

end Lantern.Proofs.RISCV64.ProcessInactivityUpdates
