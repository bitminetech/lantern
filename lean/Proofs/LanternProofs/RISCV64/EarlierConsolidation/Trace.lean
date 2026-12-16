import LanternProofs.RISCV64.EarlierConsolidation.Invoke
import LanternProofs.RISCV64.EarlierConsolidation.Body

noncomputable section
set_option maxRecDepth 262144

namespace Lantern.Proofs.RISCV64.EarlierConsolidation

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models
open Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Contract
open Lantern.Proofs.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem

open Lantern.Reference.EarlierConsolidation

variable {e d : Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : CPU} {u w z : SailMachine}


variable {xs : List Event}

def trace (e : Env) (m : Lantern.Reference.Memory) (a : Args) (l : Site) (xs : List Event) :=
  firstTrace e l ++ (xs ++ restEv e m a)

def control (e : Env) (m : Lantern.Reference.Memory) (a : Args) (l : Site) :=
  (firstTrace e l).map Event.pc ++ (subPC e l m a ++ (restEv e m a).map Event.pc)

def accesses (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  subReads e m a ++ if good m a then
    span8 e (addr (a.config + capOffset .balance))
  else []

def stores (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  if good m a then span8 e (addr a.out) else []

theorem dataAppend (e : Env) (b : Bool) (xs ys : List Event) :
    dataBytes e b (xs ++ ys) = dataBytes e b xs ++ dataBytes e b ys := by
  simp only [dataBytes,List.flatMap_append,List.filter_append]

theorem visibleTrace (v : Valid e m a) (inv : Invoked e m a l w t xs) :
    dataBytes e false (trace e m a l xs) = accesses e m a ∧
    dataBytes e true (trace e m a l xs) = stores e m a := by
  have s0 := masked v 0 (by decide)
  have s8 := masked v 8 (by decide)
  have s16 := masked v 16 (by decide)
  have s24 := masked v 24 (by decide)
  have s32 := masked v 32 (by decide)
  unfold span8 visible at s0 s8 s16 s24 s32
  simp only [trace,dataAppend,inv.reads,inv.writes,accesses,stores,restEv]
  split
  all_goals try (simp only [successEv,chooseEv,selectEv]; split)
  all_goals
    simp only [firstTrace,epiEv,destEv,tmpEv,cfgEv,bias,Nat.reduceAdd,loadEv,storeEv,dataBytes,
      List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.filter_cons,List.filter_nil,
      List.filter_append,List.nil_append,List.append_nil,show (true == false) = false from rfl,
      show (false == true) = false from rfl,beq_self_eq_true,Bool.false_eq_true,ite_false,ite_true]
    simp only [DataAccess.addresses,span8,s0,s8,s16,s24,s32,List.nil_append,List.append_nil,true_and]
  all_goals exact ⟨rfl,rfl⟩

theorem callTrace (h : Layout e a l) (inv : Invoked e m a l w t xs) :
    calls e (trace e m a l xs) = (spec).callees := by
  have cl := inv.calls
  unfold calls at cl
  unfold trace calls
  rw [List.filterMap_append,List.filterMap_append,cl]
  unfold restEv
  split
  all_goals try (simp only [successEv,chooseEv,selectEv]; split)
  all_goals simp [firstTrace,epiEv,destEv,tmpEv,cfgEv,bias,Nat.reduceAdd,loadEv,storeEv,spec,Lantern.Reference.GetTotalActiveBalance.spec,h.name,Lantern.Reference.EarlierConsolidation.spec,Lantern.Reference.ActivationChurn.spec,Lantern.Reference.BalanceChurn.spec]

theorem stackTrace (inv : Invoked e m a l w t xs) :
    stackUse e (trace e m a l xs) ≤ 224 := by
  apply stackUse_le_of_all
  intro ev hev
  have h0 : (sp e - sp e).toNat ≤ 224 := by simp
  have h48 : (sp e - frame e).toNat ≤ 224 := by
    rw [show sp e - frame e = 48#64 by unfold frame; bv_omega]
    decide
  simp only [trace,List.mem_append] at hev
  rcases hev with before|inside|after
  · simp only [firstTrace,List.mem_cons,List.not_mem_nil,or_false] at before
    · rcases before with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact h0 | exact h48
  · exact inv.depth _ inside
  · have whereSp : ev.sp = sp e ∨ ev.sp = frame e := by
      unfold restEv at after
      split at after
      all_goals try (simp only [successEv,chooseEv,selectEv] at after; split at after)
      all_goals
        simp only [epiEv,destEv,tmpEv,cfgEv,bias,Nat.reduceAdd,loadEv,storeEv,List.cons_append,List.nil_append,
          List.mem_cons,List.not_mem_nil,or_false] at after
        repeat' first
        | exact Or.inl rfl
        | exact Or.inr rfl
        | subst ev
        | rcases after with rfl|after
    change (sp e - ev.sp).toNat ≤ 224
    rcases whereSp with eq|eq
    · rw [eq]; exact h0
    · rw [eq]; exact h48

theorem stepsTrace (inv : Invoked e m a l w t xs) :
    (trace e m a l xs).length ≤ stepBound m a := by
  have len := inv.len
  unfold trace restEv stepBound
  split
  all_goals try (simp only [successEv,chooseEv,selectEv]; split)
  all_goals
    simp only [firstTrace,epiEv,loadEv,storeEv,List.length_append,List.length_cons,List.length_nil]
    omega

end Lantern.Proofs.RISCV64.EarlierConsolidation
