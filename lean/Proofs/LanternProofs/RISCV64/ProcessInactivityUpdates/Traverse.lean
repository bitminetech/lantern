import LanternProofs.InactivitySchedule
import LanternProofs.InactivityFold
import LanternProofs.RISCV64.ProcessInactivityUpdates.Row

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

theorem traverseAll (ha : admitted e m a) (he : Entry m a) (en : need a ≤ a.capacity)
    (nz : current a ≠ 0) {last : EndAt} (scan : Scan a idx last path)
    (read : Progress m a s.mem idx) (prior : valid a idx)
    (h : Ready e a.preset 132 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (source a idx))
    (g11 : s.reg 11 = addr (biasPtr a))
    (g12 : s.reg 12 = addr (recovery a))
    (g13 : s.reg 13 = addr (a.out))
    (g14 : s.reg 14 = addr (current a))
    (g15 : s.reg 15 = addr (atFlag a idx))
    (g16 : s.reg 16 = addr (dest a idx))
    (g17 : s.reg 17 = addr (a.validators - idx)) :
    ∃ v t, Ready e a.preset (returnAt last) v t ∧
      Segment e u s v t (eventsLog e a (path)) ∧
      (∀ q, ¬Writable a q → t.mem q = m q) ∧
      Held e t ∧
      Result m a (t.reg 10).toNat t.mem := by
  induction scan generalizing u s with
  | done =>
    obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_11,v1_12,v1_13,v1_14,v1_15,v1_16,v1_17⟩ := runTest ha he h keep g10 g11 g12 g13 g14 g15 g16 g17
    rw [ite_eq_left (by omega)] at h1
    obtain ⟨u2,s2,h2,p2,b2,k2,v2_10⟩ := runDone ha he h1 k1 v1_13
    rw [b1] at b2
    obtain ⟨output,stored,frame⟩ := read.finish he (Nat.le_refl _) b2
    exact ⟨u2,s2,h2,p1.join (p2),frame,k2,by rw [Result,ite_eq_left en,v2_10];exact ⟨rfl,.inl (success he (.inr prior) output stored)⟩⟩
  | @fail idx hi err =>
    obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_11,v1_12,v1_13,v1_14,v1_15,v1_16,v1_17⟩ := runTest ha he h keep g10 g11 g12 g13 g14 g15 g16 g17
    rw [ite_eq_right (by omega)] at h1
    have read1 : Progress m a s1.mem idx := by rw [b1];exact read
    obtain ⟨u2,s2,h2,p2,b2,k2,v2_10,v2_11,v2_12,v2_13,v2_14,v2_15,v2_16,v2_17⟩ := doRow ha he read1 hi nz h1 k1 v1_10 v1_11 v1_12 v1_13 v1_14 v1_15 v1_16 v1_17
    rw [ite_eq_left err] at h2 b2
    rw [← List.append_assoc]
    rw [show eventsLog e a (.test :: _) = testLog e a ++ eventsLog e a _ from rfl,appLog]
    obtain ⟨u3,s3,h3,p3,b3,k3,v3_10⟩ := runInvalid ha he h2 k2 v2_13
    obtain ⟨output,stored,frame⟩ := b2.finish he (Nat.le_of_lt hi) b3
    exact ⟨u3,s3,h3,p1.join (p2.join (p3)),frame,k3,by rw [Result,ite_eq_left en,v3_10];exact ⟨rfl,.inr (rejected he nz hi prior err output stored)⟩⟩
  | @more idx last l hi ok tail ih =>
    obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_11,v1_12,v1_13,v1_14,v1_15,v1_16,v1_17⟩ := runTest ha he h keep g10 g11 g12 g13 g14 g15 g16 g17
    rw [ite_eq_right (by omega)] at h1
    have read1 : Progress m a s1.mem idx := by rw [b1];exact read
    obtain ⟨u2,s2,h2,p2,b2,k2,v2_10,v2_11,v2_12,v2_13,v2_14,v2_15,v2_16,v2_17⟩ := doRow ha he read1 hi nz h1 k1 v1_10 v1_11 v1_12 v1_13 v1_14 v1_15 v1_16 v1_17
    rw [ite_eq_right ok] at h2 b2
    rw [← List.append_assoc]
    rw [show eventsLog e a (.test :: _) = testLog e a ++ eventsLog e a _ from rfl,appLog]
    obtain ⟨u3,s3,h3,p3,b3,k3,v3_10,v3_11,v3_12,v3_13,v3_14,v3_15,v3_16,v3_17⟩ := runNext ha he hi h2 k2 v2_10 v2_11 v2_12 v2_13 v2_14 v2_15 v2_16 v2_17
    rw [← b3] at b2
    obtain ⟨u4,s4,h4,p4,b4,k4,res⟩ := ih b2 (nextValid prior ok) h3 k3 v3_10 v3_11 v3_12 v3_13 v3_14 v3_15 v3_16 v3_17
    exact ⟨u4,s4,h4,p1.join (p2.join (p3.join (p4))),b4,k4,res⟩

end Lantern.Proofs.RISCV64.ProcessInactivityUpdates
