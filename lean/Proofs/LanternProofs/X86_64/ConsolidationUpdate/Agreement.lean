import LanternProofs.X86_64.ConsolidationUpdate.ChildSafe
namespace Lantern.Proofs.X86_64.EarlierConsolidation

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.EarlierConsolidation
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem


variable {e d : Contract.Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : Cpu}


variable {viewer viewer' : Contract.Env}

theorem agreementIn {xs ys : Trace} (h : Layout e a l)
    (v : Valid e m a)
    (he : Entry m a) (base : e.base = d.base) (sp : e.cpu.regs.get .rsp = d.cpu.regs.get .rsp)
    (pub : SamePublic viewer viewer')
    (agree : ∀ p, readable m a p → m p = n p)
    (x : Viewed e viewer m a l f xs) (y : Viewed d viewer' n a l g ys) :
    xs.map Prod.fst = ys.map Prod.fst ∧
    dataBytes viewer false (obs e.cpu xs) = dataBytes viewer' false (obs d.cpu ys) ∧
    dataBytes viewer true (obs e.cpu xs) = dataBytes viewer' true (obs d.cpu ys) ∧
    calls e (obs e.cpu xs) = calls d (obs d.cpu ys) := by
  have inp := Lantern.Reference.ActivationCall.inputs (n := n) he.toEntry (fun p hp => agree p (.inl hp))
  have shift := shifted (n := n) h v he (fun p hp => agree p (.inl hp))
  have status : good m a = good n a := by unfold good; rw [inp.base.status_eq]
  obtain ⟨vb,text,_,size,_,vs,_,_⟩ := pub
  have mask : visible viewer = visible viewer' := by
    funext p
    simp only [visible,stack,stackLow,code,vs,size,vb,text]
    rfl
  have arg : args e a = args d a := by simp only [args,tmp,slot,rsp,sp]
  have sub : activeArgs e a = activeArgs d a := by simp only [activeArgs,slot,rsp,sp]
  have same : Lantern.Proofs.X86_64.BalanceChurn.good m (args e a) = Lantern.Proofs.X86_64.BalanceChurn.good n (args d a) := (subStatus inp).trans (by rw [arg])
  have rd : nestedReadsIn viewer e m a = nestedReadsIn viewer' d n a := by
    have before : Lantern.Proofs.X86_64.BalanceChurn.calleeReads viewer m (activeArgs e a) = Lantern.Proofs.X86_64.BalanceChurn.calleeReads viewer' n (activeArgs d a) := by
      rw [Lantern.Proofs.X86_64.BalanceChurn.readsEq shift,sub]
      simp only [Lantern.Proofs.X86_64.BalanceChurn.calleeReads,stack,stackLow,code,vs,size,vb,text]
      rfl
    have mask' : Lantern.Proofs.X86_64.BalanceChurn.visible viewer = Lantern.Proofs.X86_64.BalanceChurn.visible viewer' := mask
    unfold nestedReadsIn
    rw [before]
    simp only [Lantern.Proofs.X86_64.BalanceChurn.added,same]
    simp only [Lantern.Proofs.X86_64.BalanceChurn.extraReads,mask',arg]
  have pc : calleePCs e l m a = calleePCs d l n a := by
    unfold calleePCs
    dsimp only
    rw [lantern_get_total_active_balance.pcs_congr shift,sub]
    simp only [Lantern.Proofs.X86_64.BalanceChurn.tailTrace,same]
    rfl
  refine ⟨?_,?_,?_,x.part.callsEq.trans y.part.callsEq.symm⟩
  · rw [x.pcs,y.pcs,control,control,pc]
    have first : firstTrace e l = firstTrace d l := by simp only [firstTrace,disp,base]
    have last : tailTrace e m a = tailTrace d n a := by
      simp only [tailTrace,branchTrace,loadTrace,calcTrace,storeTrace,lastTrace,status,base]
    rw [first,last]
  · rw [x.part.readsEq,y.part.readsEq,rd]
    simp only [added,extraReads,status,mask]
  · rw [x.part.writesEq,y.part.writesEq]
    simp only [stores,status,mask]

end Lantern.Proofs.X86_64.EarlierConsolidation

namespace Lantern.Proofs.X86_64.GloasConsolidation

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GloasConsolidation
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem


variable {k : Kind} {e d : Contract.Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : Cpu}


variable {viewer viewer' : Contract.Env}

theorem agreementIn {xs ys : Trace} (h : Layout k e a l)
    (v : Valid k e m a)
    (he : Entry k m a) (base : e.base = d.base) (sp : e.cpu.regs.get .rsp = d.cpu.regs.get .rsp)
    (pub : SamePublic viewer viewer')
    (agree : ∀ p, readable k m a p → m p = n p)
    (x : Observed e viewer k m a l f xs) (y : Observed d viewer' k n a l g ys) :
    xs.map Prod.fst = ys.map Prod.fst ∧
    dataBytes viewer false (obs e.cpu xs) = dataBytes viewer' false (obs d.cpu ys) ∧
    dataBytes viewer true (obs e.cpu xs) = dataBytes viewer' true (obs d.cpu ys) ∧
    calls e (obs e.cpu xs) = calls d (obs d.cpu ys) := by
  have inp := Lantern.Reference.BalanceCall.inputs (m₂ := n) he.balance (fun p hp => agree p (.inl hp))
  have shift := shifted (n := n) h v he (fun p hp => agree p (.inl hp))
  have status : good m a = good n a := by unfold good; rw [inp.status_eq]
  obtain ⟨vb,text,_,size,_,vs,_,_⟩ := pub
  have mask : visible viewer = visible viewer' := by
    funext p
    simp only [visible,stack,stackLow,code,vs,size,vb,text]
    rfl
  have arg : args e a = args d a := by simp only [args,tmp,slot,rsp,sp]
  have rd : calleeReads viewer m (args e a) = calleeReads viewer' n (args d a) := by
    rw [readsEq shift,arg]
    simp only [calleeReads,stack,stackLow,code,vs,size,vb,text]
    rfl
  have pc : calleePCs e l m a = calleePCs d l n a := by
    unfold calleePCs
    rw [lantern_get_total_active_balance.pcs_congr shift,arg]
  refine ⟨?_,?_,?_,x.part.callsEq.trans y.part.callsEq.symm⟩
  · rw [x.pcs,y.pcs,control,control,pc]
    have first : firstTrace e l = firstTrace d l := by simp only [firstTrace,disp,base]
    have last : tailTrace e k m a = tailTrace d k n a := by
      simp only [tailTrace,branchTrace,loadTrace,calcTrace,roundTrace,storeTrace,lastTrace,status,base]
    rw [first,last]
  · rw [x.part.readsEq,y.part.readsEq,rd]
    simp only [added,extraReads,status,mask]
  · rw [x.part.writesEq,y.part.writesEq]
    simp only [stores,status,mask]

end Lantern.Proofs.X86_64.GloasConsolidation
