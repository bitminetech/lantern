import LanternProofs.X86_64.EarlierConsolidation.Equal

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


theorem agreement {xs ys : Trace} (h : Layout e a l) (h' : Layout d a l)
    (v : Valid e m a) (v' : Valid d n a)
    (he : Entry m a) (he' : Entry n a) (pub : SamePublic e d)
    (agree : ∀ p, readable m a p → m p = n p)
    (run : Run e.fetch e.cpu xs f) (cl : closes 0 xs = true)
    (run' : Run d.fetch d.cpu ys g) (cl' : closes 0 ys = true) :
    xs.map Prod.fst = ys.map Prod.fst ∧
    dataBytes e false (obs e.cpu xs) = dataBytes d false (obs d.cpu ys) ∧
    dataBytes e true (obs e.cpu xs) = dataBytes d true (obs d.cpu ys) ∧
    calls e (obs e.cpu xs) = calls d (obs d.cpu ys) := by
  obtain ⟨_,_,x,_,_⟩ := evaluate h v he
  obtain ⟨_,_,y,_,_⟩ := evaluate h' v' he'
  obtain ⟨rfl,rfl⟩ := closes_unique run cl x.part.run x.closed
  obtain ⟨rfl,rfl⟩ := closes_unique run' cl' y.part.run y.closed
  have inp := Lantern.Reference.ActivationCall.inputs (n := n) he.toEntry (fun p hp => agree p (.inl hp))
  have shift := shifted (n := n) h v he (fun p hp => agree p (.inl hp))
  have status : good m a = good n a := by unfold good; rw [inp.base.status_eq]
  obtain ⟨base,text,_,size,_,sp,_,_⟩ := pub
  have mask : visible e = visible d := by
    funext p
    simp only [visible,stack,stackLow,code,sp,size,base,text]
    rfl
  have arg : args e a = args d a := by simp only [args,tmp,slot,rsp,sp]
  have sub : activeArgs e a = activeArgs d a := by simp only [activeArgs,slot,rsp,sp]
  have same : Lantern.Proofs.X86_64.BalanceChurn.good m (args e a) = Lantern.Proofs.X86_64.BalanceChurn.good n (args d a) := (subStatus inp).trans (by rw [arg])
  have rd : nestedReads e m a = nestedReads d n a := by
    have before : Lantern.Proofs.X86_64.BalanceChurn.calleeReads e m (activeArgs e a) = Lantern.Proofs.X86_64.BalanceChurn.calleeReads d n (activeArgs d a) := by
      rw [Lantern.Proofs.X86_64.BalanceChurn.readsEq shift,sub]
      simp only [Lantern.Proofs.X86_64.BalanceChurn.calleeReads,stack,stackLow,code,sp,size,base,text]
      rfl
    have mask' : Lantern.Proofs.X86_64.BalanceChurn.visible e = Lantern.Proofs.X86_64.BalanceChurn.visible d := mask
    unfold nestedReads nestedReadsIn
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
  · rw [x.part.readsEq,y.part.readsEq,reads,reads,rd]
    simp only [added,extraReads,status,mask]
  · rw [x.part.writesEq,y.part.writesEq]
    simp only [stores,status,mask]

theorem publicTrace : (spec).PublicTrace (machine) := by
  intro e d m n a f g r s he he' ha hb pub bytes ex ey
  obtain ⟨l,h,h'⟩ := pub.2 a ha.2 hb.2
  obtain ⟨xs,run,cx,rfl⟩ := ex
  obtain ⟨ys,run',cy,rfl⟩ := ey
  obtain ⟨pc,rd,wr,cls⟩ := agreement h h' ha.1 hb.1 he he' pub.1 (fun p hp => bytes p hp (fun z => z))
    run cx run' cy
  exact ⟨rd,wr,cls,rfl,by simpa only [project,List.length_map] using congrArg List.length pc⟩


def controlExecution (e : Contract.Env) (f : Cpu) (pcs : List Val) : Prop :=
  ∃ tr, Run e.fetch e.cpu tr f ∧ closes 0 tr = true ∧ pcs = tr.map Prod.fst

theorem controlTrace :
    ∀ (e d : (machine).Env) (m n : Lantern.Reference.Memory) (a : Args)
      (f g : (machine).Final) (xs ys : List Lantern.Reference.Address),
      (spec).entry m a → (spec).entry n a →
      (machine).admissible e m a → (machine).admissible d n a → (machine).samePublic e d →
      (∀ p, (spec).readable m a p → ¬(spec).secret m a p → m p = n p) →
      controlExecution e f xs → controlExecution d g ys → xs = ys := by
  intro e d m n a f g xs ys he he' ha hb pub bytes ex ey
  obtain ⟨l,h,h'⟩ := pub.2 a ha.2 hb.2
  obtain ⟨_,run,cx,rfl⟩ := ex
  obtain ⟨_,run',cy,rfl⟩ := ey
  exact (agreement h h' ha.1 hb.1 he he' pub.1 (fun p hp => bytes p hp (fun z => z)) run cx run' cy).1

end Lantern.Proofs.X86_64.EarlierConsolidation
