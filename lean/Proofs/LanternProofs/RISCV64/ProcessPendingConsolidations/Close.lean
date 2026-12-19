import LanternProofs.ConsolidationsSchedule
import LanternProofs.ConsolidationsFold
import LanternProofs.RISCV64.ProcessPendingConsolidations.Copy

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

theorem closeAll (ha : admitted e m a) (he : Entry m a)
    (read : Progress m a s.mem xs) (le : idx ≤ a.count)
    (h : Ready e a.mode 176 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (ticket a idx))
    (g12 : s.reg 12 = addr (a.count - idx))
    (g13 : s.reg 13 = addr (a.out))
    (g14 : s.reg 14 = addr (following a))
    (g28 : s.reg 28 = addr (queueField a))
    (g7 : s.reg 7 = addr (field a)) :
    ∃ v t, Ready e a.mode 240 v t ∧
      Segment e u s v t (eventsLog e a (Lantern.Proofs.ProcessPendingConsolidations.close a idx)) ∧
      Unchanged m a t.mem ∧
      Held e t ∧
      Stored a xs t.mem ∧
      Remaining a idx t.mem ∧
      HoldsU64 t.mem a.out 0 ∧
      t.reg 10 = addr (0) := by
  obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_11,v1_12,v1_13,v1_14,v1_28,v1_7⟩ := runFinish ha he read h keep g10 g11 g12 g13 g14 g28 g7
  unfold Lantern.Proofs.ProcessPendingConsolidations.close
  by_cases c1 : a.count - idx = a.count
  · rw [ite_eq_left c1] at h1
    rw [ite_eq_left c1]
    obtain ⟨u2,s2,h2,p2,b2,k2,v2_10⟩ := runDone ha he h1 k1 v1_13
    rw [b1] at b2
    have hz : idx = 0 := by omega
    subst idx
    obtain ⟨stored,remq,fr⟩ := Lantern.Proofs.ProcessPendingConsolidations.finish he read.stored (read.remaining he) read.frame b2
    exact ⟨u2,s2,h2,p1.join (p2),fr,k2,stored,remq,⟨b2.value ▸ GetEligibleValidatorIndices.u64At_lt _ _,b2.value⟩,v2_10⟩
  rw [ite_eq_right c1] at h1
  rw [ite_eq_right c1]
  obtain ⟨u2,s2,h2,p2,b2,k2,v2_10,v2_11,v2_12,v2_13,v2_14,v2_28,v2_7⟩ := runCount ha he h1 k1 v1_10 v1_11 v1_12 v1_13 v1_14 v1_28 v1_7
  rw [b1] at b2
  obtain ⟨sh,load⟩ := startShift he read (by omega) le b2
  obtain ⟨u3,s3,h3,p3,b3,k3,v3_10,v3_11,v3_12,v3_13⟩ := runCompact ha he load h2 k2 v2_10 v2_11 v2_12 v2_13 v2_14 v2_28 v2_7
  rw [← b3] at sh
  obtain ⟨u4,s4,h4,p4,b4,k4,xsDone,qDone,output,st⟩ := copyAll (n:=a.count - idx) ha he sh (by omega) h3 k3 v3_10 v3_11 v3_12 v3_13
  exact ⟨u4,s4,h4,p1.join (p2.join (p3.join (p4))),b4,k4,xsDone,qDone,output,st⟩

end Lantern.Proofs.RISCV64.ProcessPendingConsolidations
