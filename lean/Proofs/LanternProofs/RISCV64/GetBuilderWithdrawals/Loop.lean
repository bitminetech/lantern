import LanternProofs.GetBuilderWithdrawals
import LanternProofs.RISCV64.GetBuilderWithdrawals.Logs

noncomputable section
namespace Lantern.Proofs.RISCV64.GetBuilderWithdrawals

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.GetBuilderWithdrawals
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.GetBuilderWithdrawals

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


variable {idx : Nat}

theorem sweep (ha : admitted e m a) (he : Entry m a) (idx n : Nat)
    (bound : idx+n = count a)
    (h : Ready e a.preset 104 u s) (orig : Bank m a (5 + idx*6) s.mem)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (source a idx))
    (g11 : s.reg 11 = addr (a.first + idx))
    (g12 : s.reg 12 = addr (n))
    (g13 : s.reg 13 = addr (dest a idx))
    (g15 : s.reg 15 = addr (2^40)) :
    ∃ v t, Ready e a.preset 180 v t ∧
      Segment e u s v t (loopLog e a idx n) ∧
      Held e t ∧
      Result m a (t.reg 10).toNat t.mem ∧
      (∀ q, ¬Writable a q → t.mem q = m q) := by
  induction n generalizing idx u s with
  | zero =>
    rw [loopLog]
    obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_11,v1_12,v1_13,v1_15⟩ := runTest ha (by have := countLt a;omega) h orig keep g10 g11 g12 g13 g15
    rw [ite_eq_left rfl] at h1
    rw [show 5 + idx*6 = total a by unfold total;omega] at b1
    obtain ⟨u2,s2,h2,p2,b2,k2,v2_10⟩ := runDone ha h1 b1 k1
    refine ⟨u2,s2,h2,p1.join p2,k2,?_,b2.frame⟩
    rw [v2_10];exact b2.finish he
  | succ n ih =>
    have hi : idx < count a := by omega
    rw [loopLog]
    obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_11,v1_12,v1_13,v1_15⟩ := runTest ha (by have := countLt a;omega) h orig keep g10 g11 g12 g13 g15
    rw [ite_eq_right (Nat.succ_ne_zero _)] at h1
    obtain ⟨u2,s2,h2,p2,b2,k2,v2_10,v2_11,v2_12,v2_13,v2_15⟩ := runPair ha he hi h1 b1 k1 v1_10 v1_11 v1_12 v1_13 v1_15
    obtain ⟨u3,s3,h3,p3,b3,k3,v3_10,v3_11,v3_12,v3_13,v3_15⟩ := runBytes ha he hi h2 b2 k2 v2_10 v2_11 v2_12 v2_13 v2_15
    obtain ⟨u4,s4,h4,p4,b4,k4,v4_10,v4_11,v4_12,v4_13,v4_15⟩ := runNext ha h3 b3 k3 v3_10 v3_11 v3_12 v3_13 v3_15
    rw [show 5 + idx*6+6 = 5+(idx+1)*6 by omega] at b4
    obtain ⟨v,t,ht,pw,kt,res,frame⟩ := ih (idx+1) (by omega) h4 b4 k4 v4_10 v4_11 v4_12 v4_13 v4_15
    exact ⟨v,t,ht,p1.join (p2.join (p3.join (p4.join pw))),kt,res,frame⟩

end Lantern.Proofs.RISCV64.GetBuilderWithdrawals
