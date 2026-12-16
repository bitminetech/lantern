import LanternProofs.RISCV64.BaseReward.Invoke
import LanternProofs.RISCV64.BaseReward.Body

noncomputable section
set_option maxRecDepth 262144

namespace Lantern.Proofs.RISCV64.BaseReward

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

open Lantern.Reference.GetBaseRewardPerIncrement

variable {e d viewer : Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : CPU} {u w z : SailMachine}


variable {xs ys : List Event}

def trace (e : Env) (m : Lantern.Reference.Memory) (a : Args) (l : Site) (xs ys : List Event) :=
  firstTrace e l ++ (xs ++ restEv e m a l ys)

def tailPCs (e : Env) (m : Lantern.Reference.Memory) (a : Args) (l : Site) :=
  [e.base+16#64] ++ (if good m a then (rootTrace e l).map Event.pc ++
    (lantern_integer_squareroot.pcs l.root (total m a) ++ (mathTrace e ++ storeEv e a).map Event.pc)
    else []) ++ (epiEv e).map Event.pc

def names (m : Lantern.Reference.Memory) (a : Args) :=
  ["lantern_get_total_active_balance","lantern_get_current_epoch","lantern_compute_epoch_at_slot"] ++
    if good m a then ["lantern_integer_squareroot"] else []

def control (e : Env) (m : Lantern.Reference.Memory) (a : Args) (l : Site) :=
  (firstTrace e l).map Event.pc ++ (activePCs l m (args e a) ++ tailPCs e m a l)

def accesses (e viewer : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  readsAt viewer m (args e a)

def stores (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  if good m a then span8 e (addr a.out) else []

theorem dataAppend (e : Env) (b : Bool) (xs ys : List Event) :
    dataBytes e b (xs ++ ys) = dataBytes e b xs ++ dataBytes e b ys := by
  simp only [dataBytes,List.flatMap_append,List.filter_append]

set_option maxHeartbeats 1000000 in
theorem visibleTrace (incl : ∀ p, stack e p → stack viewer p) (v : Valid e m a) (inv : Invoked e viewer m a l w t xs) (path : RootPath e m a l ys) :
    dataBytes viewer false (trace e m a l xs ys) = accesses e viewer m a ∧
    dataBytes viewer true (trace e m a l xs ys) = stores viewer m a := by
  have s0 := masked incl v 0 (by decide)
  have s8 := masked incl v 8 (by decide)
  have s16 := masked incl v 16 (by decide)
  have s32 := masked incl v 32 (by decide)
  unfold span8 visible at s0 s8 s16 s32
  simp only [trace,dataAppend,inv.reads,inv.writes,accesses,stores,restEv]
  split
  · rename_i ok
    simp only [dataBytes,List.flatMap_append,path.access ok,rootAccess]
    simp only [firstTrace,epiEv,rootTrace,mathTrace,storeEv,
      List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.filter_cons,List.filter_nil,
      List.filter_append,List.nil_append,List.append_nil,show (true == false) = false from rfl,
      show (false == true) = false from rfl,beq_self_eq_true,Bool.false_eq_true,ite_false,ite_true]
    simp only [DataAccess.addresses,span8,s0,s8,s16,s32,List.nil_append,List.append_nil,true_and]
    rfl
  · simp only [dataBytes]
    simp only [firstTrace,epiEv,
      List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.filter_cons,List.filter_nil,
      List.filter_append,List.nil_append,List.append_nil,show (true == false) = false from rfl,
      show (false == true) = false from rfl,beq_self_eq_true,Bool.false_eq_true,ite_false,ite_true]
    simp only [DataAccess.addresses,s0,s32,List.append_nil,true_and]

theorem callTrace (h : Layout e a l) (inv : Invoked e viewer m a l w t xs) (path : RootPath e m a l ys) :
    calls e (trace e m a l xs ys) = names m a := by
  have cl := inv.calls
  unfold calls at cl
  unfold trace calls
  rw [List.filterMap_append,List.filterMap_append,cl]
  have flat : ys.filterMap (fun ev => ev.target.map e.calleeName) = [] := by
    apply List.filterMap_eq_nil_iff.mpr
    intro ev mem
    rw [(path.flat ev mem).2]
    rfl
  unfold restEv names
  split <;> simp [firstTrace,epiEv,rootTrace,mathTrace,storeEv,
    h.name,h.rootName,flat]

theorem stackTrace (inv : Invoked e viewer m a l w t xs) (path : RootPath e m a l ys) :
    stackUse e (trace e m a l xs ys) ≤ 176 := by
  apply stackUse_le_of_all
  intro ev hev
  have h0 : (sp e - sp e).toNat ≤ 176 := by simp
  have h48 : (sp e - frame e).toNat ≤ 176 := by
    rw [show sp e - frame e = 48#64 by unfold frame; bv_omega]
    decide
  simp only [trace,List.mem_append] at hev
  rcases hev with before|inside|after
  · simp only [firstTrace,List.mem_cons,List.not_mem_nil,or_false] at before
    rcases before with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact h0 | exact h48
  · exact inv.depth _ inside
  · have whereSp : ev.sp = sp e ∨ ev.sp = frame e := by
      unfold restEv at after
      split at after
      all_goals
        simp only [epiEv,rootTrace,mathTrace,storeEv,List.mem_append,
          List.mem_cons,List.not_mem_nil,or_false] at after
      · rcases after with (rfl|((rfl|rfl|rfl|rfl)|root|((rfl|rfl|rfl|rfl|rfl|rfl)|rfl|rfl)))|(rfl|rfl|rfl) <;>
          first | exact Or.inl rfl | exact Or.inr rfl | exact Or.inr (path.flat _ root).1
      · rcases after with rfl|rfl|rfl|rfl <;> first | exact Or.inl rfl | exact Or.inr rfl
    change (sp e - ev.sp).toNat ≤ 176
    rcases whereSp with eq|eq
    · rw [eq]; exact h0
    · rw [eq]; exact h48

theorem stepsTrace (inv : Invoked e viewer m a l w t xs) (path : RootPath e m a l ys) :
    (trace e m a l xs ys).length ≤ stepBound m a := by
  have len := inv.len
  unfold trace restEv stepBound
  split
  all_goals have bound := path.steps
  all_goals
    simp only [firstTrace,epiEv,rootTrace,mathTrace,storeEv,List.length_append,List.length_cons,List.length_nil]
    omega

end Lantern.Proofs.RISCV64.BaseReward
