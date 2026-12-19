import LanternProofs.AddBuilderScan
import LanternProofs.AddBuilderToRegistry
import LanternProofs.RISCV64.AddBuilderToRegistry.Writer

noncomputable section
namespace Lantern.Proofs.RISCV64.AddBuilderToRegistry

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.AddBuilderToRegistry
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.AddBuilderToRegistry

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


variable {idx : Nat}

open GetIndexForNewBuilder (findRem)

theorem scan (ha : admitted e m a) (he : Entry m a) (idx n : Nat)
    (bound : idx+n = a.count) (found : index m a = findRem m a.scan idx n)
    (h : Ready e a.preset 32 u s) (orig : s.mem = m)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (a.key))
    (g12 : s.reg 12 = addr (a.version))
    (g13 : s.reg 13 = addr (a.recipient))
    (g14 : s.reg 14 = addr (a.amount))
    (g15 : s.reg 15 = addr (a.slot))
    (g17 : s.reg 17 = addr (field a))
    (g5 : s.reg 5 = addr (pos a idx))
    (g16 : s.reg 16 = addr (now m a))
    (g6 : s.reg 6 = addr (n)) :
    ∃ v t, Ready e a.preset (returnAt m a) v t ∧
      Segment e u s v t (scanLog e m a idx n) ∧
      Held e t ∧
      result m a (t.reg 10).toNat t.mem ∧
      (∀ q, ¬Writable a q → t.mem q = m q) := by
  induction n generalizing idx u s with
  | zero =>
    rw [findRem] at found
    have eq : idx = a.count := by omega
    subst eq
    rw [scanLog]
    obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_11,v1_12,v1_13,v1_14,v1_15,v1_17,v1_5,v1_16,v1_6⟩ := runTest ha (by have := incLt he;omega) h orig keep g10 g11 g12 g13 g14 g15 g17 g5 g16 g6
    rw [ite_eq_left rfl] at h1
    obtain ⟨u2,s2,h2,p2,b2,k2,v2_10,v2_11,v2_12,v2_13,v2_14,v2_15,v2_17,v2_5⟩ := runRoom ha he h1 b1 k1 v1_10 v1_11 v1_12 v1_13 v1_14 v1_15 v1_17 v1_5
    by_cases ok : enough m a
    · rw [ite_eq_right ((canAppend found).mp ok)] at h2
      rw [returnAt,ite_eq_left ok,ite_eq_left ok]
      have same : pos a a.count = target m a := by rw [target,found]
      rw [same] at v2_5
      obtain ⟨u3,s3,h3,p3,b3,k3,v3_11,v3_12,v3_13,v3_14,v3_15,v3_5⟩ := runExtend ha he found ok h2 b2 k2 v2_10 v2_11 v2_12 v2_13 v2_14 v2_15 v2_17 v2_5
      obtain ⟨v,t,ht,pw,kt,res,frame⟩ := writer ha he h3 b3 k3 v3_11 v3_12 v3_13 v3_14 v3_15 v3_5
      exact ⟨v,t,ht,p1.join (p2.join (p3.join pw)),kt,res,frame⟩
    · rw [ite_eq_left (show gap a < 96 from by exact Decidable.byContradiction (fun h => ok ((canAppend found).mpr h)))] at h2
      rw [returnAt,ite_eq_right ok,ite_eq_right ok]
      obtain ⟨u3,s3,h3,p3,b3,k3,v3_10⟩ := runFail ha h2 b2 k2
      refine ⟨u3,s3,h3,p1.join (p2.join p3),k3,?_,fun q _ => congrFun b3 q⟩
      rw [v3_10,result,ite_eq_right ok]
      exact ⟨rfl,b3⟩
  | succ n ih =>
    have hi : idx < a.count := by omega
    rw [scanStep he] at found
    rw [scanLog]
    obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_11,v1_12,v1_13,v1_14,v1_15,v1_17,v1_5,v1_16,v1_6⟩ := runTest ha (by have := incLt he;omega) h orig keep g10 g11 g12 g13 g14 g15 g17 g5 g16 g6
    rw [ite_eq_right (Nat.succ_ne_zero _)] at h1
    obtain ⟨u2,s2,h2,p2,b2,k2,v2_10,v2_11,v2_12,v2_13,v2_14,v2_15,v2_17,v2_5,v2_16,v2_6⟩ := runDue ha he hi h1 b1 k1 v1_10 v1_11 v1_12 v1_13 v1_14 v1_15 v1_17 v1_5 v1_16 v1_6
    by_cases late : now m a < due m a idx
    · rw [ite_eq_left late] at h2
      rw [ite_eq_left late]
      rw [ite_eq_right (by omega)] at found
      obtain ⟨u4,s4,h4,p4,b4,k4,v4_10,v4_11,v4_12,v4_13,v4_14,v4_15,v4_17,v4_5,v4_16,v4_6⟩ := runNext ha h2 b2 k2 v2_10 v2_11 v2_12 v2_13 v2_14 v2_15 v2_17 v2_5 v2_16 v2_6
      obtain ⟨v,t,ht,pw,kt,res,frame⟩ := ih (idx+1) (by omega) found h4 b4 k4 v4_10 v4_11 v4_12 v4_13 v4_14 v4_15 v4_17 v4_5 v4_16 v4_6
      exact ⟨v,t,ht,p1.join (p2.join (p4.join pw)),kt,res,frame⟩
    · rw [ite_eq_right late] at h2
      rw [ite_eq_right late]
      obtain ⟨u3,s3,h3,p3,b3,k3,v3_10,v3_11,v3_12,v3_13,v3_14,v3_15,v3_17,v3_5,v3_16,v3_6⟩ := runBalance ha he hi h2 b2 k2 v2_10 v2_11 v2_12 v2_13 v2_14 v2_15 v2_17 v2_5 v2_16 v2_6
      by_cases empty : funds m a idx = 0
      · rw [ite_eq_left empty] at h3
        rw [ite_eq_left (And.intro (Nat.le_of_not_gt late) empty)] at found
        have bank := reuse he (show index m a < a.count by omega)
        rw [returnAt,ite_eq_left bank.ready,ite_eq_left empty]
        have bank3 : Bank m a 0 s3.mem := by rw [b3];exact bank
        rw [show pos a idx = target m a by rw [target,found]] at v3_5
        obtain ⟨v,t,ht,pw,kt,res,frame⟩ := writer ha he h3 bank3 k3 v3_11 v3_12 v3_13 v3_14 v3_15 v3_5
        exact ⟨v,t,ht,p1.join (p2.join (p3.join pw)),kt,res,frame⟩
      · rw [ite_eq_right empty] at h3
        rw [ite_eq_right empty]
        rw [ite_eq_right (by omega)] at found
        obtain ⟨u4,s4,h4,p4,b4,k4,v4_10,v4_11,v4_12,v4_13,v4_14,v4_15,v4_17,v4_5,v4_16,v4_6⟩ := runNext ha h3 b3 k3 v3_10 v3_11 v3_12 v3_13 v3_14 v3_15 v3_17 v3_5 v3_16 v3_6
        obtain ⟨v,t,ht,pw,kt,res,frame⟩ := ih (idx+1) (by omega) found h4 b4 k4 v4_10 v4_11 v4_12 v4_13 v4_14 v4_15 v4_17 v4_5 v4_16 v4_6
        exact ⟨v,t,ht,p1.join (p2.join (p3.join (p4.join pw))),kt,res,frame⟩

end Lantern.Proofs.RISCV64.AddBuilderToRegistry
