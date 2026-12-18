import LanternProofs.ARM64.AppMetObs.Bridge

namespace Lantern.ARM64.AppMetObs
open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.AppMetObs
open Lantern.Proofs.ARM64.Contract
open Lantern.Proofs.ARM64.lantern_metrics_observe (path RMemory instrs)
open Lantern.ARM64.AppObservationEvents

set_option maxHeartbeats 1500000

variable {e : Env} {m b : RMemory} {a : Args} {u s t : State} {op : Instr}

theorem childStep (ha : admitted e m a) (he : Entry b a) (rel : MemRel e a s.mem)
    (hf : (subprog e a).fetchMem s.mem s.pc = some op)
    (member : Event.mk s.pc s.sp (dataAccesses op s) none ∈ path (nested e a u) b a.plan) :
    MemRel e a ((subprog e a).evalInst op s).mem ∧
      e.mkEvent op s = ⟨s.pc,s.sp,dataAccesses op s,none⟩ := by
  obtain ⟨_,_,j,pc⟩ := eventShape member
  have found := Lantern.Proofs.ARM64.lantern_metrics_observe.fetch
    (s:=s) (i:=j) ha.1.child rel.nested pc
  change (subprog e a).fetchMem s.mem s.pc = _ at found
  have eq := Option.some.inj (hf.symm.trans found)
  have writes : Writes a s op := by
    intro p hp i hi
    have access := pathAccess he (e:=nested e a u)
      (x:=⟨true,p,8⟩) (List.mem_flatMap.mpr ⟨_,member,hp⟩)
    exact access _ (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩)
  rw [eq] at writes ⊢
  rw [ha.1.event]
  exact preserve ha he rel _ j _ writes

theorem liftChild (ha : admitted e m a) (he : Entry b a)
    {log : List Event} {depth : Nat}
    (walk : DWalk (subprog e a) (fun i x => ⟨x.pc,x.sp,dataAccesses i x,none⟩) depth s t log)
    (rel : MemRel e a s.mem) (members : ∀ x ∈ log, x ∈ path (nested e a u) b a.plan) :
    DWalk (subprog e a) e.mkEvent depth s t log ∧ MemRel e a t.mem := by
  induction walk with
  | last live hf last alive =>
    obtain ⟨next,eq⟩ := childStep ha he rel hf (members _ (by simp))
    refine ⟨?_,next⟩
    rw [← eq]
    exact .last live hf last alive
  | step live hf nr rest ih =>
    obtain ⟨next,eq⟩ := childStep ha he rel hf (members _ (List.mem_cons_self))
    obtain ⟨tail,last⟩ := ih next (fun x hx => members _ (List.mem_cons_of_mem _ hx))
    refine ⟨?_,last⟩
    rw [← eq]
    exact .step live hf nr tail

end Lantern.ARM64.AppMetObs
