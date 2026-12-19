import LanternProofs.InactivitySchedule
import LanternProofs.InactivityFold
import LanternProofs.RISCV64.ProcessInactivityUpdates.Traverse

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

theorem prepare (ha : admitted e m a) (he : Entry m a)
    (read : Progress m a s.mem 0)
    (h : Ready e a.preset 60 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (a.config))
    (g13 : s.reg 13 = addr (a.out))
    (g17 : s.reg 17 = addr (a.validators))
    (g7 : s.reg 7 = addr (field a))
    (g14 : s.reg 14 = addr (current a)) :
    ∃ v t, Ready e a.preset 108 v t ∧
      Segment e u s v t (eventsLog e a (setup a)) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 11 = addr (biasPtr a) ∧
      t.reg 13 = addr (a.out) ∧
      t.reg 17 = addr (a.validators) ∧
      t.reg 7 = addr (field a) ∧
      t.reg 14 = addr (current a) ∧
      t.reg 12 = addr (recovery a) ∧
      t.reg 28 = addr (flagsField a) := by
  obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_11,v1_13,v1_17,v1_7,v1_14,v1_12,v1_28,v1_5⟩ := runFinal ha he read h keep g10 g11 g13 g17 g7 g14
  unfold setup
  by_cases c1 : a.finalized.toNat < current a
  · rw [ite_eq_left c1] at h1
    rw [ite_eq_left c1,biasPtr,ite_eq_left c1]
    obtain ⟨u2,s2,h2,p2,b2,k2,v2_10,v2_11,v2_13,v2_17,v2_7,v2_14,v2_12,v2_28⟩ := runDelay ha he c1 h1 k1 v1_10 v1_11 v1_13 v1_17 v1_7 v1_14 v1_12 v1_28 v1_5
    by_cases c2 : a.finalized.toNat+5 < current a
    · rw [ite_eq_left c2] at h2
      rw [ite_eq_left c2,recoveryOff c2]
      exact ⟨u2,s2,h2,p1.join (p2),by rw [b2,b1],k2,v2_10,v2_11,v2_13,v2_17,v2_7,v2_14,v2_12,v2_28⟩
    rw [ite_eq_right c2] at h2
    rw [ite_eq_right c2,recoveryOn c1 c2]
    have read2 : Progress m a s2.mem 0 := by rw [b2,b1];exact read
    obtain ⟨u3,s3,h3,p3,b3,k3,v3_10,v3_11,v3_13,v3_17,v3_7,v3_14,v3_12,v3_28⟩ := runRate ha he read2 h2 k2 v2_10 v2_11 v2_13 v2_17 v2_7 v2_14 v2_12 v2_28
    exact ⟨u3,s3,h3,p1.join (p2.join (p3)),by rw [b3,b2,b1],k3,v3_10,v3_11,v3_13,v3_17,v3_7,v3_14,v3_12,v3_28⟩
  rw [ite_eq_right c1] at h1
  rw [ite_eq_right c1,biasPtr,ite_eq_right c1,recovery,ite_eq_right (fun h => c1 h.1)]
  obtain ⟨u2,s2,h2,p2,b2,k2,v2_10,v2_11,v2_13,v2_17,v2_7,v2_14,v2_12,v2_28⟩ := runInvalidTime ha he h1 k1 v1_10 v1_11 v1_13 v1_17 v1_7 v1_14 v1_12 v1_28
  exact ⟨u2,s2,h2,p1.join (p2),by rw [b2,b1],k2,v2_10,v2_11,v2_13,v2_17,v2_7,v2_14,v2_12,v2_28⟩

theorem route (ha : admitted e m a) (he : Entry m a) {last : EndAt} (sched : Schedule a last path)
    (h : Ready e a.preset 0 u s) (orig : s.mem = m)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (a.config))
    (g12 : s.reg 12 = addr (a.scratch))
    (g13 : s.reg 13 = addr (a.out)) :
    ∃ v t, Ready e a.preset (returnAt last) v t ∧
      Segment e u s v t (eventsLog e a (path)) ∧
      (∀ q, ¬Writable a q → t.mem q = m q) ∧
      Held e t ∧
      Result m a (t.reg 10).toNat t.mem := by
  have read : Progress m a s.mem 0 := by rw [orig];exact Lantern.Proofs.ProcessInactivityUpdates.begin he
  obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_11,v1_13,v1_17,v1_7⟩ := runRoom ha he read h keep g10 g11 g12 g13
  cases sched with
  | short low =>
    rw [ite_eq_left low] at h1
    obtain ⟨u2,s2,h2,p2,b2,k2,v2_10⟩ := runShort ha h1 k1
    have same : s2.mem = m := by rw [b2,b1,orig]
    exact ⟨u2,s2,h2,p1.join (p2),fun _ _ => congrFun same _,k2,by rw [Result,ite_eq_right (Nat.not_le.mpr low),v2_10];exact ⟨rfl,same⟩⟩
  | zero en hz =>
    rw [ite_eq_right (Nat.not_lt.mpr en)] at h1
    have read1 : Progress m a s1.mem 0 := by rw [b1];exact read
    obtain ⟨u2,s2,h2,p2,b2,k2,v2_10,v2_11,v2_13,v2_17,v2_7,v2_14⟩ := runGenesis ha he read1 h1 k1 v1_10 v1_11 v1_13 v1_17 v1_7
    rw [ite_eq_left hz] at h2
    obtain ⟨u3,s3,h3,p3,b3,k3,v3_10⟩ := runDone ha he h2 k2 v2_13
    rw [b2] at b3
    obtain ⟨output,stored,frame⟩ := read1.finish he (Nat.zero_le _) b3
    exact ⟨u3,s3,h3,p1.join (p2.join (p3)),frame,k3,by rw [Result,ite_eq_left en,v3_10];exact ⟨rfl,.inl (success he (.inl hz) output (genesis hz stored))⟩⟩
  | @go last l en nz scan =>
    rw [ite_eq_right (Nat.not_lt.mpr en)] at h1
    have read1 : Progress m a s1.mem 0 := by rw [b1];exact read
    obtain ⟨u2,s2,h2,p2,b2,k2,v2_10,v2_11,v2_13,v2_17,v2_7,v2_14⟩ := runGenesis ha he read1 h1 k1 v1_10 v1_11 v1_13 v1_17 v1_7
    rw [ite_eq_right nz] at h2
    have read2 : Progress m a s2.mem 0 := by rw [b2,b1];exact read
    obtain ⟨u3,s3,h3,p3,b3,k3,v3_10,v3_11,v3_13,v3_17,v3_7,v3_14,v3_12,v3_28⟩ := prepare ha he read2 h2 k2 v2_10 v2_11 v2_13 v2_17 v2_7 v2_14
    have read3 : Progress m a s3.mem 0 := by rw [b3,b2,b1];exact read
    obtain ⟨u4,s4,h4,p4,b4,k4,v4_10,v4_11,v4_12,v4_13,v4_14,v4_15,v4_16,v4_17⟩ := runInit ha he read3 h3 k3 v3_10 v3_11 v3_13 v3_17 v3_7 v3_14 v3_12 v3_28
    have read4 : Progress m a s4.mem 0 := by rw [b4,b3,b2,b1];exact read
    obtain ⟨u5,s5,h5,p5,b5,k5,res⟩ := traverseAll ha he en nz scan read4 (by intro i hi;omega) h4 k4 v4_10 v4_11 v4_12 v4_13 v4_14 v4_15 v4_16 v4_17
    rw [show eventsLog e a (.room :: .genesis :: _) = roomLog e a ++ (genesisLog e a ++ eventsLog e a _) from rfl,appLog]
    exact ⟨u5,s5,h5,p1.join (p2.join (p3.join (p4.join (p5)))),b5,k5,res⟩

end Lantern.Proofs.RISCV64.ProcessInactivityUpdates
