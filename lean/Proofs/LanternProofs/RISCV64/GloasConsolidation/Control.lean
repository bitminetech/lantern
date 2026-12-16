import LanternProofs.RISCV64.GloasConsolidation.Equal

noncomputable section
set_option maxRecDepth 262144

namespace Lantern.Proofs.RISCV64.GloasConsolidation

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

open Lantern.Reference.GloasConsolidation

variable {k : Kind} {e d : Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : CPU} {u w z : SailMachine}

theorem agreement {xs ys : List Event} {f g : Contract.Final} (h : Layout k e a l) (h' : Layout k d a l)
    (v : Valid k e m a) (v' : Valid k d n a)
    (he : Entry k m a) (he' : Entry k n a) (pub : SamePublic e d)
    (agree : ∀ p, readable k m a p → m p = n p)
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
  have inp := Lantern.Reference.BalanceCall.inputs (m₂ := n) he.balance (fun p hp => agree p (.inl hp))
  have same := Lantern.Reference.BalanceCall.inputs (m₂ := n) (relocated h v he)
    (fun p hp => agree p (.inl (((Lantern.Reference.BalanceCall.inputs (m₂ := m) he.balance (fun _ _ => rfl)).readable_iff _ p).mp hp)))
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
  refine ⟨?_,?_,?_,obs.calls.trans obs'.calls.symm⟩
  · have eq : activePCs l m (args e a) = activePCs l n (args e a) := _root_.Lantern.RISCV64.lantern_get_total_active_balance.pcs_congr same _ _ _
    rw [obs.pcs,obs'.pcs,control,control,eq,argsEq]
    simp only [firstTrace,restEv,successEv,status,cfgEv,loadEv,divEv,roundEv,lastEv,
      destEv,storeEv,epiEv,cell,frameEq,base,spEq]
  · rw [obs.reads,obs'.reads,accesses,accesses,reads]
    simp only [span8,mask,status]
  · rw [obs.writes,obs'.writes,stores,stores]
    simp only [span8,mask,status]

theorem publicTrace (k : Kind) : (spec k).PublicTrace (machine k) := by
  intro e d m n a f g r s he he' ha hb pub bytes ex ey
  obtain ⟨l,h,h'⟩ := pub.2 a ha.2 hb.2
  obtain ⟨xs,run,rfl⟩ := ex
  obtain ⟨ys,run',rfl⟩ := ey
  obtain ⟨pc,rd,wr,cls⟩ := agreement (f := f) (g := g) h h' ha.1 hb.1 he he' pub.1 (fun p hp => bytes p hp (fun z => z))
    run run'
  exact ⟨rd,wr,cls,rfl,by simpa only [project,List.length_map] using congrArg List.length pc⟩

def controlExecution (e : Contract.Env) (f : Contract.Final) (pcs : List (BitVec 64)) : Prop :=
  ∃ tr, e.execRun e.sail e.cpu f.sail f.cpu tr ∧ pcs = tr.map Event.pc

theorem controlTrace (k : Kind) :
    ∀ (e d : (machine k).Env) (m n : Lantern.Reference.Memory) (a : Args)
      (f g : (machine k).Final) (xs ys : List Lantern.Reference.Address),
      (spec k).entry m a → (spec k).entry n a →
      (machine k).admissible e m a → (machine k).admissible d n a → (machine k).samePublic e d →
      (∀ p, (spec k).readable m a p → ¬(spec k).secret m a p → m p = n p) →
      controlExecution e f xs → controlExecution d g ys → xs = ys := by
  intro e d m n a f g xs ys he he' ha hb pub bytes ex ey
  obtain ⟨l,h,h'⟩ := pub.2 a ha.2 hb.2
  obtain ⟨_,run,rfl⟩ := ex
  obtain ⟨_,run',rfl⟩ := ey
  exact (agreement (f := f) (g := g) h h' ha.1 hb.1 he he' pub.1 (fun p hp => bytes p hp (fun z => z)) run run').1

end Lantern.Proofs.RISCV64.GloasConsolidation
