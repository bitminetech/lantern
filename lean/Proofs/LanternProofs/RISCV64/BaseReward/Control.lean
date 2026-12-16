import LanternProofs.RISCV64.BaseReward.Equal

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

variable {e d : Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : CPU} {u w z : SailMachine}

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
  obtain ⟨_,_,rfl⟩ := _root_.Lantern.RISCV64.lantern_get_total_active_balance.SailDWalk.unique w run
  obtain ⟨_,_,rfl⟩ := _root_.Lantern.RISCV64.lantern_get_total_active_balance.SailDWalk.unique w' run'
  have inp := Lantern.Reference.BalanceCall.inputs (m₂ := n) he.balance (fun p hp => agree p hp)
  have same := Lantern.Reference.BalanceCall.inputs (m₂ := n) (relocated h v he)
    (fun p hp => agree p (((Lantern.Reference.BalanceCall.inputs (m₂ := m) he.balance (fun _ _ => rfl)).readable_iff _ p).mp hp))
  have status : good m a = good n a := by unfold good; rw [inp.status_eq]
  obtain ⟨base,text,_,size,_,_,stk,_⟩ := pub
  have mask : visible e = visible d := by
    funext p
    simp only [visible,stack,image,stk,size,base,text]
  have spEq : sp e = sp d := stk
  have frameEq : frame e = frame d := by unfold frame; rw [spEq]
  have argsEq : args e a = args d a := by unfold args tmp; rw [frameEq]
  have reads : readsAt e m (args e a) = readsAt d n (args d a) := by
    unfold readsAt
    rw [mask,activeReadsEq same,argsEq]
  refine ⟨?_,?_,?_,?_⟩
  · have eq : activePCs l m (args e a) = activePCs l n (args e a) := _root_.Lantern.RISCV64.lantern_get_total_active_balance.pcs_congr same _ _ _
    rw [obs.pcs,obs'.pcs,control,control,eq,argsEq]
    simp only [firstTrace,tailPCs,status,rootTrace,mathTrace,storeEv,epiEv,cell,frameEq,base,spEq,
      total,GetTotalActiveBalance.expectedTotalActiveBalance,inp.total]
  · rw [obs.reads,obs'.reads]
    exact reads
  · rw [obs.writes,obs'.writes,stores,stores]
    simp only [span8,mask,status]
  · rw [obs.calls,obs'.calls]
    simp only [names,status]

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

end Lantern.Proofs.RISCV64.BaseReward
