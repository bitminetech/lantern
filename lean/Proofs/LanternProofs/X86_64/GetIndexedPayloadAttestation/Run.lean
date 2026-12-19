import LanternProofs.PayloadIndexSchedule
import LanternProofs.X86_64.GetIndexedPayloadAttestation.CallSort

namespace Lantern.Proofs.X86_64.GetIndexedPayloadAttestation

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetIndexedPayloadAttestation
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.GetIndexedPayloadAttestation
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.GetPtc (count width slotsPerEpoch)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {j : Nat}

variable {path : Tape}

theorem terminal (ha : admitted e m a) (he : Entry m a) {last : EndAt}
    (h : Ready e a t (returnAt last)) (res : Exit m a t last) :
    ∃ f, Run e.fetch t (suffix e a last) f ∧ closes 0 (suffix e a last) = true ∧ Returned e f ∧
      Result m a (f.regs.get .rax).toNat f.mem.read ∧ Unchanged m a f.mem.read ∧
      SafeLog e a (obs t (suffix e a last)) ∧
      accessList (obs t (suffix e a last)) = extra e a last ∧ calls e (obs t (suffix e a last)) = [] := by
  by_cases sort : last = .sort
  · subst last;exact runSort ha he h res
  have atRet : returnAt last = 258 ∨ returnAt last = 264 := by
    cases last <;> first | decide | contradiction
  have ex : Unchanged m a t.mem.read ∧ Result m a (t.regs.get .rax).toNat t.mem.read := by
    cases last <;> first | exact res | contradiction
  have endTrace : suffix e a last = retLog e (returnAt last) := by
    cases last <;> first | rfl | contradiction
  have endData : extra e a last = retAcc e := by
    cases last <;> first | rfl | contradiction
  rw [endTrace,endData]
  obtain ⟨f,ret,closed,hret,same,st,ds,cs,lo⟩ := finish ha h atRet
  have last : SafeLog e a (obs t (retLog e (returnAt last))) := by
    apply localSafeLog lo ds
    · intro x hx
      obtain rfl := List.mem_singleton.mp hx
      intro q hq ns
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hq
      exact (ns (returnByte ha i (List.mem_range.mp hi))).elim
    · rw [cs];simp

  refine ⟨f,ret,closed,hret,?_,?_,last,ds,cs⟩
  · rw [st,same];exact ex.2
  · rw [same];exact ex.1

theorem run (ha : admitted e m a) (he : Entry m a) {last : EndAt} {path : Tape}
    (sched : Schedule a last path) :
    ∃ f, Run e.fetch e.cpu (trace e a last path) f ∧ closes 0 (trace e a last path) = true ∧
      Returned e f ∧ Result m a (f.regs.get .rax).toNat f.mem.read ∧
      (∀ q, ¬Writable a q → f.mem.read q = m q) ∧
      SafeLog e a (obs e.cpu (trace e a last path)) ∧
      accessList (obs e.cpu (trace e a last path)) = eventsData e a path ++ extra e a last ∧
      calls e (obs e.cpu (trace e a last path)) = [] := by
  obtain ⟨t,h,steps,res⟩ := route ha he sched (funext ha.2.1.memory) (Ready.init ha)
      (ha.2.1.argValues 0 (by change 0 < 4; decide))
      (ha.2.1.argValues 1 (by change 1 < 4; decide))
      (ha.2.1.argValues 2 (by change 2 < 4; decide))
      (ha.2.1.argValues 3 (by change 3 < 4; decide))

  obtain ⟨f,ret,closed,hret,result,frame,good,ds,cs⟩ := terminal ha he h res
  have seen := steps.observed (suffix e a last)
  refine ⟨f,steps.run.append ret,steps.close closed,hret,result,frame,?_,?_,?_⟩
  · rw [trace,seen];exact (steps.good (safeRoute ha he sched.bounds.1)).join good
  · rw [trace,seen,accessList,List.flatMap_append]
    exact congr (congrArg List.append steps.accesses) ds
  · rw [trace,seen,calls_append,steps.silent,cs];rfl

end Lantern.Proofs.X86_64.GetIndexedPayloadAttestation
