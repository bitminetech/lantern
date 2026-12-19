import LanternProofs.X86_64.GetUnslashedParticipatingIndices.Route
import LanternProofs.GetUnslashedParticipatingIndices
import LanternProofs.X86_64.GetUnslashedParticipatingIndices.Return

namespace Lantern.Proofs.X86_64.GetUnslashedParticipatingIndices

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetUnslashedParticipatingIndices
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.GetUnslashedParticipatingIndices
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}

theorem run (ha : admitted e m a) (he : Entry m a) {last : EndAt} {path : Tape}
    (sched : Schedule m a last path) :
    ∃ f, Run e.fetch e.cpu (trace e a last path) f ∧ closes 0 (trace e a last path) = true ∧
      Returned e f ∧ Result m a (f.regs.get .rax).toNat f.mem.read ∧
      (∀ q, ¬Writable a q → f.mem.read q = m q) ∧
      SafeLog e a (obs e.cpu (trace e a last path)) ∧
      accessList (obs e.cpu (trace e a last path)) = eventsData e a path ++ retAcc e ∧
      calls e (obs e.cpu (trace e a last path)) = [] := by
  obtain ⟨t,h,steps,frame,res⟩ := route ha he sched (Ready.init ha) (funext ha.2.1.memory)
      (ha.2.1.argValues 0 (by change 0 < 5; decide))
      (ha.2.1.argValues 1 (by change 1 < 5; decide))
      (ha.2.1.argValues 2 (by change 2 < 5; decide))
      (ha.2.1.argValues 3 (by change 3 < 5; decide))
      (ha.2.1.argValues 4 (by change 4 < 5; decide))
  obtain ⟨f,ret,closed,hret,same,st,ds,cs,lo⟩ := finish ha h (lastAt last)
  have seen := steps.observed (retLog e (returnAt last))
  have last : SafeLog e a (obs t (retLog e (returnAt last))) := by
    apply localSafeLog lo ds
    · intro x hx
      obtain rfl := List.mem_singleton.mp hx
      intro q hq ns
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hq
      exact (ns (returnByte ha i (List.mem_range.mp hi))).elim
    · rw [cs];simp
  refine ⟨f,steps.run.append ret,steps.close closed,hret,?_,?_,?_,?_,?_⟩
  · rw [st,same];exact res
  · rw [same];exact frame
  · rw [trace,seen];exact (steps.good (safeRoute ha he sched.bounds.1)).join last
  · rw [trace,seen,accessList,List.flatMap_append]
    exact congr (congrArg List.append steps.accesses) ds
  · rw [trace,seen,calls_append,steps.silent,cs];rfl



end Lantern.Proofs.X86_64.GetUnslashedParticipatingIndices
