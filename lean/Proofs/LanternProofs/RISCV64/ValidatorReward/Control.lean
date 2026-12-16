import LanternProofs.RISCV64.ValidatorReward.Equal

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
theorem agreement {xs ys : List Event} {f g : Contract.Final} (h : Layout e a l) (h' : Layout d a l)
    (v : Valid e m a) (v' : Valid d n a)
    (he : Entry m a) (he' : Entry n a) (pub : SamePublic e d)
    (agree : ∀ p, readable m a p → m p = n p)
    (run : e.execRun e.sail e.cpu f.sail f.cpu xs)
    (run' : d.execRun d.sail d.cpu g.sail g.cpu ys) :
    xs.map Event.pc = ys.map Event.pc ∧ dataBytes e false xs = dataBytes d false ys ∧
    dataBytes e true xs = dataBytes d true ys ∧ calls e xs = calls d ys := by
  obtain ⟨_,_,_,w,_,obs,_⟩ := evaluate h v he
  obtain ⟨_,_,_,w',_,obs',_⟩ := evaluate h' v' he'
  rw [h.run] at run
  rw [h'.run] at run'
  obtain ⟨_,_,rfl⟩ := unique w run
  obtain ⟨_,_,rfl⟩ := unique w' run'
  have inp := Lantern.Reference.BalanceCall.inputs (m₂ := n) he.balance (fun p hp => agree p (.inl hp))
  have same := shifted (n:=n) h v he (fun p hp => agree p (.inl hp))
  have both := feedInputs (n:=n) h v he (fun p hp => agree p (.inl hp))
  have status : good m a = good n a := by unfold good; rw [inp.status_eq]
  obtain ⟨base,text,_,size,_,_,stk,_⟩ := pub
  have mask : visible e = visible d := by
    funext p
    simp only [visible,stack,image,stk,size,base,text]
  have spEq : sp e = sp d := stk
  have frameEq : frame e a = frame d a := by unfold frame; rw [spEq]
  have argsEq : args e a = args d a := by unfold args tmp; rw [frameEq]
  have ar : feed e a l = feed d a l := by
    simp only [feed,argsEq,BaseReward.args,BaseReward.tmp,BaseReward.frame,canonicalSP,frameEq]
  have eq : helperPC e l m a = helperPC d l n a := by
    unfold helperPC;split
    · unfold BaseReward.activePCs
      rw [_root_.Lantern.RISCV64.lantern_get_total_active_balance.pcs_congr same,argsEq]
    next late =>
      have csp : BaseReward.sp (canonicalInc e a l) = BaseReward.sp (canonicalInc d a l) := by
        rw [canonicalSP,canonicalSP,frameEq]
      rw [ar,feed,ite_eq_right late] at both
      rw [argsEq] at same ⊢
      exact incControl (c := canonicalInc e a l) (d := canonicalInc d a l) rfl csp same both l.toSite
  refine ⟨?_,?_,?_,?_⟩
  · rw [obs.pcs,obs'.pcs,control,control,eq]
    simp only [firstTrace,tailPCs,status,rootTrace,mathTrace,lookupTrace,storeEv,epiEv,cell,frameEq,base,spEq,
      locationEq he agree,total,GetTotalActiveBalance.expectedTotalActiveBalance,inp.total]
  · rw [obs.reads,obs'.reads]
    unfold accesses readsAt
    rw [activeReadsEq both]
    simp only [ar,extra,span8,mask,status,locationEq he agree]
  · rw [obs.writes,obs'.writes,stores,stores]
    simp only [span8,mask,status]
  · rw [obs.calls,obs'.calls]
    simp only [names,helperNames,BaseReward.names,BaseReward.good,inp.status_eq,status]

theorem publicTrace : spec.PublicTrace machine := by
  intro e d m n a f g r s he he' ha hb pub bytes ex ey
  obtain ⟨l,h,h'⟩ := pub.2 a ha.2 hb.2
  obtain ⟨xs,run,rfl⟩ := ex
  obtain ⟨ys,run',rfl⟩ := ey
  obtain ⟨pc,rd,wr,cls⟩ := agreement (f := f) (g := g) h h' ha.1 hb.1 he he' pub.1 (fun p hp => bytes p hp (fun z => z))
    run run'
  exact ⟨rd,wr,cls,rfl,by simpa only [project,List.length_map] using congrArg List.length pc⟩

def controlExecution (e : Contract.Env) (f : Contract.Final) (pcs : List (BitVec 64)) : Prop :=
  ∃ tr, e.execRun e.sail e.cpu f.sail f.cpu tr ∧ pcs = tr.map Event.pc

theorem controlTrace :
    ∀ (e d : machine.Env) (m n : Lantern.Reference.Memory) (a : Args)
      (f g : machine.Final) (xs ys : List Lantern.Reference.Address),
      spec.entry m a → spec.entry n a →
      machine.admissible e m a → machine.admissible d n a → machine.samePublic e d →
      (∀ p, spec.readable m a p → ¬spec.secret m a p → m p = n p) →
      controlExecution e f xs → controlExecution d g ys → xs = ys := by
  intro e d m n a f g xs ys he he' ha hb pub bytes ex ey
  obtain ⟨l,h,h'⟩ := pub.2 a ha.2 hb.2
  obtain ⟨_,run,rfl⟩ := ex
  obtain ⟨_,run',rfl⟩ := ey
  exact (agreement (f := f) (g := g) h h' ha.1 hb.1 he he' pub.1 (fun p hp => bytes p hp (fun z => z)) run run').1

end Lantern.Proofs.RISCV64.ValidatorReward
