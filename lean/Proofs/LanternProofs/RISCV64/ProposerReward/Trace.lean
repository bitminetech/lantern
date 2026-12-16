import LanternProofs.RISCV64.ProposerReward.Body

noncomputable section
namespace Lantern.Proofs.RISCV64.ProposerReward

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

open Lantern.Reference.GetProposerReward

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000

set_option maxRecDepth 120000
set_option linter.unusedSimpArgs false

open _root_.Lantern.Proofs.RISCV64.BaseReward (access0_of_mod2_local sail_update_even retire_store_8_expanded signExtend_auipc_shift
  read64Mem_congr read64Mem_store64Mem apart_of_not_both_within apart_zero_of_mod8 addr_add_nat pc_step
  cpuPut_reg_ne cpuPut_reg_eq lp64d_preserved_ne mask1_eq_of_even canReadSpan_of ramWindow_of_canRead8
  byteIn Saved)
open _root_.Lantern.RISCV64.lantern_get_total_active_balance (isRet isCall SailDWalk iAuipc iJalr)

variable {e d : Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : CPU} {u w z : SailMachine}

open _root_.Lantern.Proofs.RISCV64.BaseReward (visible span8 readsAt activeReadsEq mem_stackUse_le_of_foldl agreed)

open BalanceCall (Inputs inputs status)

open GetTotalActiveBalance (validatorsOffset validatorsCountOffset validatorsPartOffset)

variable {xs : List Event}

def stepBound (m : Memory) (a : Args) := 16 + ValidatorReward.stepBound m a
def trace (e : Env) (m : Memory) (a : Args) (l : Site) (xs : List Event) :=
  firstTrace e a l ++ (xs ++ restEv e m a l)

def names (l : Site) (m : Memory) (a : Args) :=
  "lantern_get_base_reward" :: ValidatorReward.names l.base m a

def control (e : Env) (m : Memory) (a : Args) (l : Site) :=
  (firstTrace e a l).map Event.pc ++ (inner e l m a ++ (restEv e m a l).map Event.pc)

def stores (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  if good m a then span8 e (addr a.out) else []


open _root_.Lantern.Proofs.RISCV64.BaseReward (dataAppend)

set_option maxHeartbeats 2400000 in
theorem visibleTrace (v : Valid e m a) (inv : Invoked e m a l w t xs) :
    dataBytes e false (trace e m a l xs) = reads e m a l ∧
    dataBytes e true (trace e m a l xs) = stores e m a := by
  have dim := dims a
  have incl : ∀ p, stack e p → stack e p := fun _ st => st
  have s0 := masked incl v 0 (by omega)
  have s8 := masked incl v 8 (by omega)
  have s16 := masked incl v 16 (by omega)
  have sr := masked incl v (save a) (by unfold save;omega)
  unfold span8 visible at s0 s8 s16 sr
  simp only [trace,dataAppend,inv.reads,inv.writes,stores,restEv]
  split <;> simp only [dataBytes,firstTrace,epiEv,mathTrace,storeEv,
    List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.filter_cons,List.filter_nil,
    List.filter_append,List.nil_append,List.append_nil,show (true == false) = false from rfl,
    show (false == true) = false from rfl,beq_self_eq_true,Bool.false_eq_true,ite_false,ite_true]
  all_goals simp only [DataAccess.addresses,span8,visible,s0,s8,s16,sr,List.nil_append,List.append_nil,true_and] <;> rfl

theorem callTrace (h : Layout e a l) (inv : Invoked e m a l w t xs) :
    calls e (trace e m a l xs) = names l m a := by
  have cl := inv.calls
  unfold calls at cl
  unfold trace calls
  rw [List.filterMap_append,List.filterMap_append,cl]
  by_cases ok : good m a <;> simp [firstTrace,epiEv,restEv,mathTrace,storeEv,ok,h.name,names]

end Lantern.Proofs.RISCV64.ProposerReward
