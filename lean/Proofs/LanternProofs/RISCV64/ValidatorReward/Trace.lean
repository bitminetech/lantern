import LanternProofs.RISCV64.ValidatorReward.Body

noncomputable section
namespace Lantern.Proofs.RISCV64.ValidatorReward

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

open Lantern.Reference.GetBaseReward

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000


set_option maxRecDepth 120000
set_option linter.unusedSimpArgs false

open _root_.Lantern.Proofs.RISCV64.BaseReward (access0_of_mod2_local sail_update_even retire_store_8_expanded signExtend_auipc_shift
  read64Mem_congr read64Mem_store64Mem apart_of_not_both_within apart_zero_of_mod8 addr_add_nat pc_step
  cpuPut_reg_ne cpuPut_reg_eq lp64d_preserved_ne mask1_eq_of_even canReadSpan_of ramWindow_of_canRead8
  byteIn Saved)
open _root_.Lantern.RISCV64.lantern_get_total_active_balance (isRet isCall SailDWalk iAuipc iJalr)
variable {e d viewer : Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : CPU} {u w z : SailMachine}

open _root_.Lantern.Proofs.RISCV64.BaseReward (visible span8 readsAt activeReadsEq mem_stackUse_le_of_foldl agreed)

open BalanceCall (Inputs inputs status)

open GetTotalActiveBalance (validatorsOffset validatorsCountOffset validatorsPartOffset)
variable {xs ys : List Event}


def stepBound (m : Memory) (a : Args) := 440 + BaseReward.stepBound m a.toArgs
def trace (e : Env) (m : Memory) (a : Args) (l : Site) (xs ys : List Event) :=
  firstTrace e a l ++ (xs ++ restEv e m a l ys)

def tailPCs (e : Env) (m : Memory) (a : Args) (l : Site) :=
  [e.base+22#64] ++ (if good m a then
    (if l.k then (rootTrace e a l).map Event.pc ++ lantern_integer_squareroot.pcs l.root (total m a) else []) ++
    (lookupTrace e m a l ++ (mathTrace e a l ++ storeEv e a l)).map Event.pc
    else []) ++ (epiEv e a l).map Event.pc

def names (l : Site) (m : Memory) (a : Args) :=
  [if l.k then "lantern_get_total_active_balance" else "lantern_get_base_reward_per_increment"] ++
    (helperNames l m a ++ (if good m a then (if l.k then ["lantern_integer_squareroot"] else []) else []))

def control (e : Env) (m : Memory) (a : Args) (l : Site) :=
  (firstTrace e a l).map Event.pc ++ (helperPC e l m a ++ tailPCs e m a l)

def extra (viewer : Env) (m : Memory) (a : Args) :=
  span8 viewer (addr a.index) ++ (span8 viewer (addr (a.state + validatorsOffset a.preset + 8)) ++
    (span8 viewer (addr (a.state + validatorsOffset a.preset)) ++ span8 viewer (addr (location m a))))

def accesses (e viewer : Env) (m : Memory) (a : Args) (l : Site) :=
  readsAt viewer m (feed e a l) ++ if good m a then extra viewer m a else []

def stores (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  if good m a then span8 e (addr a.out) else []


open _root_.Lantern.Proofs.RISCV64.BaseReward (dataAppend)

set_option maxHeartbeats 2400000 in
theorem visibleTrace (incl : ∀ p, stack e p → stack viewer p) (v : Valid e m a)
    (inv : Invoked e viewer m a l w t xs) (path : RootPath e m a l ys) :
    dataBytes viewer false (trace e m a l xs ys) = accesses e viewer m a l ∧
    dataBytes viewer true (trace e m a l xs ys) = stores viewer m a := by
  have dim := dims a
  have s0 := masked incl v 0 (by omega)
  have s8 := masked incl v 8 (by omega)
  have s16 := masked incl v 16 (by omega)
  have s24 := masked incl v 24 (by omega)
  have s32 := masked incl v 32 (by omega)
  have sr := masked incl v (save a) (by unfold save;omega)
  unfold span8 visible at s0 s8 s16 s24 s32 sr
  simp only [trace,dataAppend,inv.reads,inv.writes,accesses,stores,restEv]
  split
  · rename_i ok
    cases hk : l.k
    all_goals simp only [rootPart,mathTrace,hk,Bool.false_eq_true,↓reduceIte,dataBytes,List.flatMap_append]
    case' true => simp only [path.access ok hk,rootAccess]
    all_goals
      simp only [firstTrace,epiEv,rootTrace,lookupTrace,storeEv,
        List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.filter_cons,List.filter_nil,
        List.filter_append,List.nil_append,List.append_nil,show (true == false) = false from rfl,
        show (false == true) = false from rfl,beq_self_eq_true,Bool.false_eq_true,ite_false,ite_true]
      simp only [extra,DataAccess.addresses,span8,visible,s0,s8,s16,s24,s32,sr,List.nil_append,List.append_nil,true_and]
      <;> exact ⟨rfl,rfl⟩
  · simp only [dataBytes]
    simp only [firstTrace,epiEv,
      List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.filter_cons,List.filter_nil,
      List.filter_append,List.nil_append,List.append_nil,show (true == false) = false from rfl,
      show (false == true) = false from rfl,beq_self_eq_true,Bool.false_eq_true,ite_false,ite_true]
    simp only [DataAccess.addresses,s0,s8,s16,sr,List.nil_append,List.append_nil,true_and]

theorem callTrace (h : Layout e a l) (inv : Invoked e viewer m a l w t xs) (path : RootPath e m a l ys) :
    calls e (trace e m a l xs ys) = names l m a := by
  have cl := inv.calls
  unfold calls at cl
  unfold trace calls
  rw [List.filterMap_append,List.filterMap_append,cl]
  have flat : ys.filterMap (fun ev => ev.target.map e.calleeName) = [] := by
    apply List.filterMap_eq_nil_iff.mpr
    intro ev mem
    rw [(path.flat ev mem).2]
    rfl
  have name : e.calleeName (target l) = if l.k then "lantern_get_total_active_balance"
      else "lantern_get_base_reward_per_increment" := by
    unfold target;split
    · exact h.name
    next no => exact h.incName (by simpa using no)
  unfold restEv names
  cases hk : l.k <;> by_cases ok : good m a <;>
    simp [firstTrace,epiEv,rootTrace,rootPart,lookupTrace,mathTrace,storeEv,ok,hk,name,h.rootName,flat]

end Lantern.Proofs.RISCV64.ValidatorReward
