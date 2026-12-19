import LanternProofs.GetBuilderWithdrawals
import LanternProofs.RISCV64.GetBuilderWithdrawals.Loop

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


theorem checked (ha : admitted e m a) (he : Entry m a) (valid : ¬limit a < a.used)
    (h : Ready e a.preset 40 u s) (orig : s.mem = m)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (a.number))
    (g13 : s.reg 13 = addr (a.out))
    (g15 : s.reg 15 = addr (field a))
    (g12 : s.reg 12 = addr (count a)) :
    ∃ v t, Ready e a.preset (returnAt a) v t ∧
      Segment e u s v t (checkedLog e a) ∧
      Held e t ∧
      Result m a (t.reg 10).toNat t.mem ∧
      (∀ q, ¬Writable a q → t.mem q = m q) := by
  obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_11,v1_13,v1_15,v1_12⟩ := runCheck ha he h orig keep g10 g11 g13 g15 g12
  unfold checkedLog
  by_cases bad : room a < count a
  · rw [ite_eq_left bad] at h1
    rw [ite_eq_left bad]
    obtain ⟨u2,s2,h2,p2,b2,k2,v2_10⟩ := runOverflow ha h1 b1 k1
    rw [returnAt,ite_eq_right valid,ite_eq_left bad]
    refine ⟨u2,s2,h2,p1.join p2,k2,?_,fun q _ => congrFun b2 q⟩
    rw [v2_10]
    unfold room at bad
    have ov : ¬a.first+count a < 2^64 := by omega
    refine ⟨by rw [mark,ite_eq_left (Nat.le_of_not_gt valid),ite_eq_right ov];rfl,?_,agreement he⟩
    rw [ite_eq_right (show ¬good a by unfold good;omega)]
    exact b2
  · rw [ite_eq_right bad] at h1
    rw [ite_eq_right bad]
    have ok : good a := by have := he.firstLt;unfold good;unfold room at bad;omega
    have bank : Bank m a 0 s1.mem := by rw [b1];exact initial ok m
    obtain ⟨u2,s2,h2,p2,b2,k2,v2_10,v2_11,v2_12,v2_13,v2_15⟩ := runStart ha he h1 bank k1 v1_10 v1_11 v1_13 v1_15 v1_12
    rw [returnAt,ite_eq_right valid,ite_eq_right bad]
    obtain ⟨v,t,ht,pw,kt,res,frame⟩ := sweep ha he 0 (count a) (Nat.zero_add _) h2 b2 k2 v2_10 v2_11 v2_12 v2_13 v2_15
    exact ⟨v,t,ht,p1.join (p2.join pw),kt,res,frame⟩

theorem selected (ha : admitted e m a) (he : Entry m a) (valid : ¬limit a < a.used)
    (h : Ready e a.preset 12 u s) (orig : s.mem = m)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (a.number))
    (g12 : s.reg 12 = addr (limit a))
    (g13 : s.reg 13 = addr (a.out))
    (g14 : s.reg 14 = addr (a.used)) :
    ∃ v t, Ready e a.preset (returnAt a) v t ∧
      Segment e u s v t (selectedLog e a) ∧
      Held e t ∧
      Result m a (t.reg 10).toNat t.mem ∧
      (∀ q, ¬Writable a q → t.mem q = m q) := by
  obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_11,v1_12,v1_13,v1_15,v1_14⟩ := runQueue ha he valid h orig keep g10 g11 g12 g13 g14
  unfold selectedLog
  by_cases bad : space a < a.queued
  · rw [ite_eq_left bad] at h1
    rw [ite_eq_left bad]
    rw [show space a = count a from (Nat.min_eq_left (Nat.le_of_lt bad)).symm] at v1_12
    obtain ⟨v,t,ht,pw,kt,res,frame⟩ := checked ha he valid h1 b1 k1 v1_10 v1_11 v1_13 v1_15 v1_12
    exact ⟨v,t,ht,p1.join pw,kt,res,frame⟩
  · rw [ite_eq_right bad] at h1
    rw [ite_eq_right bad]
    obtain ⟨u2,s2,h2,p2,b2,k2,v2_10,v2_11,v2_13,v2_15,v2_12⟩ := runTrim ha h1 b1 k1 v1_10 v1_11 v1_13 v1_15 v1_14
    have held : s2.reg 12 = addr (count a) := v2_12.trans (congrArg addr (Nat.min_eq_right (Nat.le_of_not_gt bad)).symm)
    obtain ⟨v,t,ht,pw,kt,res,frame⟩ := checked ha he valid h2 b2 k2 v2_10 v2_11 v2_13 v2_15 held
    exact ⟨v,t,ht,p1.join (p2.join pw),kt,res,frame⟩

theorem route (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a.preset 0 u s) (orig : s.mem = m)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (a.number))
    (g12 : s.reg 12 = addr (a.prior))
    (g13 : s.reg 13 = addr (a.out)) :
    ∃ v t, Ready e a.preset (returnAt a) v t ∧
      Segment e u s v t (routeLog e a) ∧
      Held e t ∧
      Result m a (t.reg 10).toNat t.mem ∧
      (∀ q, ¬Writable a q → t.mem q = m q) := by
  obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_11,v1_12,v1_13,v1_14⟩ := runGate ha he h orig keep g10 g11 g12 g13
  unfold routeLog
  by_cases invalid : limit a < a.used
  · rw [ite_eq_left invalid] at h1
    rw [ite_eq_left invalid]
    obtain ⟨u2,s2,h2,p2,b2,k2,v2_10⟩ := runInvalid ha h1 b1 k1
    rw [returnAt,ite_eq_left invalid]
    refine ⟨u2,s2,h2,p1.join p2,k2,?_,fun q _ => congrFun b2 q⟩
    rw [v2_10]
    refine ⟨by rw [mark,ite_eq_right (Nat.not_le_of_gt invalid)];rfl,?_,agreement he⟩
    rw [ite_eq_right (show ¬good a by unfold good;omega)]
    exact b2
  · rw [ite_eq_right invalid] at h1
    rw [ite_eq_right invalid]
    obtain ⟨v,t,ht,pw,kt,res,frame⟩ := selected ha he invalid h1 b1 k1 v1_10 v1_11 v1_12 v1_13 v1_14
    exact ⟨v,t,ht,p1.join pw,kt,res,frame⟩

end Lantern.Proofs.RISCV64.GetBuilderWithdrawals
