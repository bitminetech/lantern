import LanternProofs.X86_64.SeenAddBlock.Equal

namespace Lantern.Proofs.X86_64.SeenAddBlock

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.SeenAddBlock
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000

set_option linter.unusedSimpArgs false
open BaseReward (rsp slot bytesLoaded_of_agree val_sub_toNat_lt run_append run_mono
  readSize_eq_of_agree readSize_q_writeN_self writeN_q_unchanged Trace obs visible Outside Saved keep
  visibleOne step_mov_store_rsp_disp step_call_rel rootBytes images)
variable {e d viewer : Contract.Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : Cpu}

open Lantern.Reference (Memory)
theorem agreement {xs ys : Trace} (h : Layout e a l) (h' : Layout d a l)
    (v : Valid e m a) (v' : Valid d n a)
    (he : Entry m a) (he' : Entry n a) (pub : SamePublic e d)
    (agree : ∀ p, Readable a p → m p = n p)
    (run : Run e.fetch e.cpu xs f) (cl : closes 0 xs = true)
    (run' : Run d.fetch d.cpu ys g) (cl' : closes 0 ys = true) :
    xs.map Prod.fst = ys.map Prod.fst ∧
    bytesOf e false (obs e.cpu xs) = bytesOf d false (obs d.cpu ys) ∧
    bytesOf e true (obs e.cpu xs) = bytesOf d true (obs d.cpu ys) ∧
    calls e (obs e.cpu xs) = calls d (obs d.cpu ys) := by
  obtain ⟨s,_,_,x,_,_⟩ := evaluate h v he
  obtain ⟨t,_,_,y,_,_⟩ := evaluate h' v' he'
  obtain ⟨rfl,rfl⟩ := closes_unique run cl x.part.run x.closed
  obtain ⟨rfl,rfl⟩ := closes_unique run' cl' y.part.run y.closed

  have val := foundAgree he he' agree
  obtain ⟨base,text,_,size,_,sp,_,_⟩ := pub
  have mask : visible e = visible d := by
    funext p
    simp only [visible,stack,stackLow,Contract.code,base,text,size,sp]
    rfl
  have shown : shownBytes e = shownBytes d := by
    funext b ds
    simp only [shownBytes,stack,stackLow,Contract.code,base,text,size,sp]
    rfl
  have spEq : callAddr e = callAddr d := by unfold callAddr rsp;rw [sp]
  have maskV : vectorBytes e = vectorBytes d := by
    funext p
    simp only [vectorBytes,stack,stackLow,Contract.code,base,text,size,sp]
    rfl
  have eq : body e l s a = body d l t a ∧ data e l s a = data d l t a := by
    have reg : (child e l s).cpu.regs.get .rsp = (child d l t).cpu.regs.get .rsp :=
      x.ready.sp.trans (spEq.trans y.ready.sp.symm)
    have q := y.ready.data
    have eq1 : query e = query d := by unfold query slot rsp;rw [sp]
    have eq2 : output e = output d := by unfold output slot rsp;rw [sp]
    rw [← eq1,← eq2] at q
    unfold body data callee;rw [← eq1,← eq2]
    exact Lantern.X86_64.RootLookup.samePathAt (x.ready.data.entry he) rfl reg
      (fun p hp _ => x.ready.data.agree q he agree p hp)
  refine ⟨?_,?_,?_,?_⟩
  · rw [x.exactTrace,y.exactTrace]
    simp only [trace,firstTrace,tailTrace,limitTrace,goodTrace,fullTrace,countTrace,copyTrace,lastTrace,
      word,disp,eq.1,val,base]
  · rw [x.part.readsEq,y.part.readsEq]
    simp only [reads,initialReads,tailReads,limitReads,keyAccess,shown,mask,maskV,eq.2,val]
  · rw [x.part.writesEq,y.part.writesEq]
    simp only [stores,tailWrites,goodWrites,keyAccess,dest,index,shown,mask,maskV,eq.2,val]
  · rw [x.part.callsEq,y.part.callsEq]

theorem publicTrace : spec.PublicTrace machine := by
  intro e d m n a f g r s he he' ha hb pub bytes ex ey
  obtain ⟨l,h,h'⟩ := pub.2 a ha.2 hb.2
  obtain ⟨xs,run,cx,rfl⟩ := ex
  obtain ⟨ys,run',cy,rfl⟩ := ey
  obtain ⟨pc,rd,wr,cls⟩ := agreement h h' ha.1 hb.1 he he' pub.1 (fun p hp => bytes p hp (fun z => z))
    run cx run' cy
  exact ⟨rd,wr,cls,rfl,by simpa only [report,project,List.length_map] using congrArg List.length pc⟩


def controlExecution (e : Contract.Env) (f : Cpu) (pcs : List Val) : Prop :=
  ∃ tr, Run e.fetch e.cpu tr f ∧ closes 0 tr = true ∧ pcs = tr.map Prod.fst

theorem controlTrace :
    ∀ (e d : machine.Env) (m n : Lantern.Reference.Memory) (a : Args)
      (f g : machine.Final) (xs ys : List Lantern.Reference.Address),
      spec.entry m a → spec.entry n a →
      machine.admissible e m a → machine.admissible d n a → machine.samePublic e d →
      (∀ p, spec.readable m a p → ¬spec.secret m a p → m p = n p) →
      controlExecution e f xs → controlExecution d g ys → xs = ys := by
  intro e d m n a f g xs ys he he' ha hb pub bytes ex ey
  obtain ⟨l,h,h'⟩ := pub.2 a ha.2 hb.2
  obtain ⟨_,run,cx,rfl⟩ := ex
  obtain ⟨_,run',cy,rfl⟩ := ey
  exact (agreement h h' ha.1 hb.1 he he' pub.1 (fun p hp => bytes p hp (fun z => z)) run cx run' cy).1

end Lantern.Proofs.X86_64.SeenAddBlock
