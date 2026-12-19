import LanternProofs.BuilderPaymentsSchedule
import LanternProofs.BuilderPaymentsRotation
import LanternProofs.RISCV64.ProcessBuilderPendingPayments.Traverse

noncomputable section
namespace Lantern.Proofs.RISCV64.ProcessBuilderPendingPayments

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ProcessBuilderPendingPayments
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.ProcessBuilderPendingPayments

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)

variable {acc : Nat}

variable {path : Tape}

theorem route (ha : admitted e m a) (he : Entry m a) {last : EndAt} (sched : Schedule a last path)
    (h : Ready e a.preset 0 u s) (orig : s.mem = m)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (a.config))
    (g12 : s.reg 12 = addr (a.scratch))
    (g13 : s.reg 13 = addr (a.out)) :
    ∃ v t, Ready e a.preset (returnAt last) v t ∧
      Segment e u s v t (eventsLog e a (path)) ∧
      Unchanged m a t.mem ∧
      Held e t ∧
      Result m a (t.reg 10).toNat t.mem := by
  cases sched
  unfold routePlan
  obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_13,v1_15,v1_16,v1_28,v1_12⟩ := runRoom ha he orig h keep g10 g11 g12 g13
  by_cases c1 : room a < 40*slots a
  · rw [ite_eq_left c1] at h1
    have no : ¬sufficient a := by unfold sufficient;omega
    rw [ite_eq_right no,ite_eq_left c1]
    obtain ⟨u2,s2,h2,p2,b2,k2,v2_10⟩ := runShort ha h1 k1
    have o2 : s2.mem = m := by rw [b2,b1,orig]
    exact ⟨u2,s2,h2,p1.join (p2),fun _ _ => congrFun o2 _,k2,by rw [Result,ite_eq_right no,v2_10];exact ⟨rfl,o2⟩⟩
  rw [ite_eq_right c1] at h1
  rw [ite_eq_right c1]
  have o1 : s1.mem = m := by rw [b1,orig]
  obtain ⟨u2,s2,h2,p2,b2,k2,v2_10,v2_13,v2_15,v2_16,v2_28,v2_14,v2_7⟩ := runScratch ha he o1 h1 k1 v1_10 v1_13 v1_15 v1_16 v1_28 v1_12
  by_cases c2 : a.capacity < need a
  · rw [ite_eq_left c2] at h2
    have no : ¬sufficient a := by unfold sufficient;omega
    rw [ite_eq_right no,ite_eq_left c2]
    obtain ⟨u3,s3,h3,p3,b3,k3,v3_10⟩ := runShort ha h2 k2
    have o3 : s3.mem = m := by rw [b3,b2,b1,orig]
    exact ⟨u3,s3,h3,p1.join (p2.join (p3)),fun _ _ => congrFun o3 _,k3,by rw [Result,ite_eq_right no,v3_10];exact ⟨rfl,o3⟩⟩
  rw [ite_eq_right c2] at h2
  have en : sufficient a := by unfold sufficient;omega
  rw [ite_eq_left en,ite_eq_right c2]
  have o2 : s2.mem = m := by rw [b2,b1,orig]
  obtain ⟨u3,s3,h3,p3,b3,k3,v3_10,v3_13,v3_15,v3_16,v3_28,v3_14,v3_11,v3_12,v3_17⟩ := runInit ha he o2 h2 k2 v2_10 v2_13 v2_15 v2_16 v2_28 v2_14 v2_7
  have o3 : s3.mem = m := by rw [b3,b2,b1,orig]
  obtain ⟨u4,s4,h4,p4,b4,k4,res⟩ := traverseAll ha he en (Nat.zero_add _) (acc:=0) (by decide) (Nat.zero_add _) o3 h3 k3 v3_10 v3_13 v3_15 v3_16 v3_28 v3_14 v3_11 v3_12 v3_17
  exact ⟨u4,s4,h4,p1.join (p2.join (p3.join (p4))),b4,k4,res⟩

end Lantern.Proofs.RISCV64.ProcessBuilderPendingPayments
