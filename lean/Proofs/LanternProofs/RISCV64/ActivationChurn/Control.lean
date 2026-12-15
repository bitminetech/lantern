import LanternProofs.RISCV64.ActivationChurn.Equal

noncomputable section
set_option maxRecDepth 262144

namespace Lantern.Proofs.RISCV64.ActivationChurn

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

open Lantern.Reference.ActivationChurn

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

  have inp := Lantern.Reference.ActivationCall.inputs he (fun p hp => agree p (.inl hp))
  have capEq : cap k m a = cap k n a := Lantern.Reference.ActivationCall.configEq he agree _ (.inr (.inr rfl))
  have limitEq : Lantern.Reference.BalanceChurn.rounded k m a = Lantern.Reference.BalanceChurn.rounded k n a := by
    unfold Lantern.Reference.BalanceChurn.rounded Lantern.Reference.BalanceChurn.amount Lantern.Reference.GetTotalActiveBalance.expectedTotalActiveBalance
    rw [inp.base.total,inp.div,inp.low]
  have status : good m a = good n a := by unfold good; rw [inp.base.status_eq]
  obtain ⟨base,text,_,size,_,_,stk,_⟩ := pub
  have mask : visible e = visible d := by
    funext p
    simp only [visible,stack,image,stk,size,base,text]
  have spEq : sp e = sp d := stk
  have frameEq : frame e = frame d := by unfold frame; rw [spEq]

  have argsEq : args k e a = args k d a := by unfold args tmp; rw [frameEq]
  have both : Lantern.Reference.ActivationCall.Inputs k m n (args k e a) := atArgs inp _
  have reads : subReads k e m a = subReads k d n a := by
    have mask' : Lantern.Proofs.RISCV64.BalanceChurn.visible e = Lantern.Proofs.RISCV64.BalanceChurn.visible d := mask
    have st : Lantern.Proofs.RISCV64.BalanceChurn.good m (args k e a) = Lantern.Proofs.RISCV64.BalanceChurn.good n (args k e a) := by
      unfold Lantern.Proofs.RISCV64.BalanceChurn.good; rw [both.base.status_eq]
    unfold subReads Lantern.Proofs.RISCV64.BalanceChurn.readsAt Lantern.Proofs.RISCV64.BalanceChurn.span8
    simp only [mask',st,Lantern.Proofs.RISCV64.BalanceChurn.activeReadsEq (shifted both.base (frame e - 48#64 + 16#64).toNat)]
    rw [frameEq,argsEq]
  refine ⟨?_,?_,?_,obs.calls.trans obs'.calls.symm⟩
  · have eq : subPC k e l m a = subPC k d l n a := by
      unfold subPC
      rw [← argsEq]
      exact congrPC _ _ _ rfl (by rw [targetSP,targetSP,frameEq]) both
    rw [obs.pcs,obs'.pcs,control,control,eq]
    cases k <;> simp only [firstTrace,restEv,successEv,chooseEv,capEq,limitEq,status,cfgEv,loadEv,
      destEv,tmpEv,storeEv,epiEv,cell,frameEq,base,spEq]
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

end Lantern.Proofs.RISCV64.ActivationChurn
