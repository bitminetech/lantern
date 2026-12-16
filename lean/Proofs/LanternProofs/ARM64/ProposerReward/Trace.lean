import LanternProofs.ARM64.ProposerReward.Invoke

namespace Lantern.Proofs.ARM64.ProposerReward

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.GetProposerReward Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000

set_option linter.unusedSimpArgs false

variable {e d : Contract.Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {f g : Arm64.State}

def machine : Machine Args where
  Env := Contract.Env
  Final := Arm64.State
  admissible e m a := Admit e m a ∧ ∃ l, Layout e a l
  stack := stack
  exec := Exec
  returned := Returned
  samePublic e d := SamePublic e d ∧
    ∀ a, (∃ l, Layout e a l) → (∃ l, Layout d a l) →
      ∃ l, Layout e a l ∧ Layout d a l


open BaseReward (span8 spanWithin visible)
open GetTotalActiveBalance (validatorsOffset validatorsCountOffset)
variable {t : State} {tr : List Event}

open BaseReward (dataAppend)
open GetBaseReward (locationEq location_read location_fit offset_read)
abbrev accesses := ValidatorReward.accesses
abbrev stores := ValidatorReward.stores

def names (m : Lantern.Reference.Memory) (a : Args) :=
  "lantern_get_base_reward" :: BaseReward.names m a.toArgs
def stepBound (m : Lantern.Reference.Memory) (a : Args) := 13 + ValidatorReward.stepBound m a
def trace (e : Env) (m : Lantern.Reference.Memory) (a : Args) (l : Site) (xs : List Event) :=
  preTrace e a l ++ (xs ++ suffixTrace e m a)
def control (e : Env) (m : Lantern.Reference.Memory) (a : Args) (l : Site) :=
  (preTrace e a l).map Event.pc ++ (inner e m a l ++ (suffixTrace e m a).map Event.pc)

structure Observed (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (l : Site) (xs : List Event) : Prop where
  reads : dataBytes e false xs = accesses e m a
  writes : dataBytes e true xs = stores e m a
  calls : Contract.calls e xs = names m a
  stack : stackUse e xs ≤ bound a
  steps : xs.length ≤ stepBound m a
  control : xs.map Event.pc = ProposerReward.control e m a l


theorem visibleTrace (v : Admit e m a) (inv : Invoked e m a l t tr) :
    dataBytes e false (trace e m a l tr) = accesses e m a ∧
    dataBytes e true (trace e m a l tr) = stores e m a := by
  have empty (k : Nat) (hk : k + 8 ≤ 32) : span8 e (addr (frameBase e a + k)) = [] :=
    ValidatorReward.spanEmpty e (slotFits v hk) (slotInside v hk)
  have b0 : span8 e (addr (frameBase e a)) = [] := empty 0 (by decide)
  have b8 := empty 8 (by decide)
  have b16 := empty 16 (by decide)
  have b24 := empty 24 (by decide)
  simp only [trace,dataAppend,inv.reads,inv.writes,stores,ValidatorReward.stores,suffixTrace]
  split
  all_goals simp only [preTrace,saveTrace,reserveEvent,savedArgs,epilogue,atStep,row,dataBytes,calcTrace,writeTrace,
    List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.filter_cons,List.filter_nil,
    List.filter_append,List.nil_append,List.append_nil,show (true == false) = false from rfl,
    show (false == true) = false from rfl,beq_self_eq_true,Bool.false_eq_true,ite_false,ite_true]
  all_goals unfold span8 visible at b0 b8 b16 b24
  all_goals simp only [DataAccess.addresses,span8,visible,tmp,b0,b8,b16,b24,
    List.nil_append,List.append_nil,true_and,List.append_assoc]
  all_goals first | exact ⟨rfl,rfl⟩ | rfl

theorem stackTrace (v : Admit e m a) (inv : Invoked e m a l t tr) :
    stackUse e (trace e m a l tr) ≤ bound a := by
  have rm := room v
  have diff : (e.state.sp - addr (frameBase e a)).toNat ≤ bound a := by
    have eq : e.state.sp = addr (frameBase e a) + addr (own a) := by
      rw [frameAddress,rm.1];simp [addr]
    rw [eq,show ∀ x y : BitVec 64, x+y-x = y from by intros;bv_omega,BitVec.toNat_ofNat]
    exact Nat.le_trans (Nat.mod_le ..) rm.2.2
  have parts (xs ys : List Event) :
      (∀ x ∈ xs ++ ys, (e.state.sp - x.low).toNat ≤ bound a) ↔
      (∀ x ∈ xs, (e.state.sp - x.low).toNat ≤ bound a) ∧
      (∀ x ∈ ys, (e.state.sp - x.low).toNat ≤ bound a) := by
    simp only [List.mem_append,or_imp,forall_and]
  have same : (e.state.sp - e.state.sp).toNat ≤ bound a := by simp
  apply stackUse_le_of_all
  rw [trace,parts,parts]
  refine ⟨?_,BaseReward.mem_stackUse_le_of_foldl inv.stack,?_⟩
  · simp only [preTrace,saveTrace,savedArgs,reserveEvent,row,parts,List.forall_mem_cons,
      List.not_mem_nil,false_implies,true_and,and_true,implies_true,diff,same,and_self]
  · by_cases ok : GetBaseReward.code m a = Status.OK <;>
      simp only [suffixTrace,calcTrace,writeTrace,epilogue,atStep,row,parts,List.forall_mem_cons,
        List.not_mem_nil,false_implies,true_and,and_true,implies_true,diff,same,and_self,ok,ite_true,ite_false]

theorem observed (h : Layout e a l) (v : Admit e m a) (inv : Invoked e m a l t tr) :
    Observed e m a l (trace e m a l tr) := by
  have ⟨rd,wr⟩ := visibleTrace v inv
  refine ⟨rd,wr,?_,stackTrace v inv,?_,?_⟩
  · have cl := inv.calls
    unfold calls at cl
    unfold trace calls
    rw [List.filterMap_append,List.filterMap_append,cl]
    by_cases ok : GetBaseReward.code m a = Status.OK <;>
      simp [names,suffixTrace,preTrace,saveTrace,reserveEvent,savedArgs,calcTrace,writeTrace,epilogue,atStep,row,h.name,ok]
  · have le := inv.steps
    unfold trace suffixTrace stepBound
    split <;> simp only [preTrace,saveTrace,savedArgs,calcTrace,writeTrace,epilogue,List.length_append,List.length_cons,List.length_nil] <;> omega
  · rw [trace,List.map_append,List.map_append,inv.pc];rfl

end Lantern.Proofs.ARM64.ProposerReward
