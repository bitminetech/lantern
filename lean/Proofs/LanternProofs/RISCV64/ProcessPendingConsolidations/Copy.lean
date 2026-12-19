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

theorem copyAll (ha : admitted e m a) (he : Entry m a)
    (sh : Shifting m a xs k j s.mem) (fuel : k+j+n = a.count)
    (h : Ready e a.mode 196 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (ticket a j))
    (g11 : s.reg 11 = addr (ticket a (k+j)))
    (g12 : s.reg 12 = addr (a.count-(k+j)))
    (g13 : s.reg 13 = addr (a.out)) :
    ∃ v t, Ready e a.mode 240 v t ∧
      Segment e u s v t (eventsLog e a (shifting n (k+j) j)) ∧
      Unchanged m a t.mem ∧
      Held e t ∧
      Stored a xs t.mem ∧
      Remaining a k t.mem ∧
      HoldsU64 t.mem a.out 0 ∧
      t.reg 10 = addr (0) := by
  induction n generalizing j u s with
  | zero =>
    obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_11,v1_12,v1_13⟩ := runCopyTest ha he h keep g10 g11 g12 g13
    rw [ite_eq_left (by omega)] at h1
    obtain ⟨u2,s2,h2,p2,b2,k2,v2_10⟩ := runDone ha he h1 k1 v1_13
    rw [b1] at b2
    obtain ⟨stored,remq,fr⟩ := Lantern.Proofs.ProcessPendingConsolidations.finish he sh.stored (sh.finish he (by omega)) sh.frame b2
    exact ⟨u2,s2,h2,p1.join (p2),fr,k2,stored,remq,⟨b2.value ▸ GetEligibleValidatorIndices.u64At_lt _ _,b2.value⟩,v2_10⟩
  | succ n ih =>
    have hi : k+j < a.count := by omega
    have hj : j < a.count := by omega
    obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_11,v1_12,v1_13⟩ := runCopyTest ha he h keep g10 g11 g12 g13
    rw [ite_eq_right (by omega)] at h1
    have load : u64At s1.mem (ticket a (k+j)) = src a (k+j) := by rw [b1];exact (sh.unread _ (Nat.le_refl _) hi).1
    obtain ⟨u2,s2,h2,p2,b2,k2,v2_10,v2_11,v2_12,v2_13,v2_5⟩ := runReadSource ha he load hi h1 k1 v1_10 v1_11 v1_12 v1_13
    obtain ⟨u3,s3,h3,p3,b3,k3,v3_10,v3_11,v3_12,v3_13⟩ := runPutSource ha he hj h2 k2 v2_10 v2_11 v2_12 v2_13 v2_5
    rw [b2,b1] at b3
    obtain ⟨u4,s4,h4,p4,b4,k4,v4_10,v4_11,v4_12,v4_13,v4_5⟩ := runReadTarget ha he (sh.second he hi b3) hi h3 k3 v3_10 v3_11 v3_12 v3_13
    obtain ⟨u5,s5,h5,p5,b5,k5,v5_10,v5_11,v5_12,v5_13⟩ := runPutTarget ha he hj h4 k4 v4_10 v4_11 v4_12 v4_13 v4_5
    obtain ⟨u6,s6,h6,p6,b6,k6,v6_10,v6_11,v6_12,v6_13⟩ := runBump ha he hi h5 k5 v5_10 v5_11 v5_12 v5_13
    rw [b4] at b5
    have nx := sh.push he hi b3 b5
    rw [← b6] at nx
    obtain ⟨u7,s7,h7,p7,b7,k7,xsDone,qDone,output,st⟩ := ih nx (by omega) h6 k6 v6_10 v6_11 v6_12 v6_13
    exact ⟨u7,s7,h7,p1.join (p2.join (p3.join (p4.join (p5.join (p6.join (p7)))))),b7,k7,xsDone,qDone,output,st⟩

end Lantern.Proofs.RISCV64.ProcessPendingConsolidations
