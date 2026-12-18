import LanternProofs.OnTickCalc
import LanternProofs.X86_64.OnTick.Return

namespace Lantern.Proofs.X86_64.OnTick

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.OnTick
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.OnTick
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}



open Lantern.Reference.OnTickPerSlot (slotsPerEpoch)
open Lantern.Reference.ForkDataRoot (Wrote)

theorem run (ha : admitted e m a) (he : Entry m a) :
    ∃ f, Run e.fetch e.cpu (trace e m a) f ∧ closes 0 (trace e m a) = true ∧
      Returned e f ∧ result m a (f.regs.get .rax).toNat f.mem.read ∧
      (∀ q, ¬writable a q → f.mem.read q = m q) ∧
      SafeLog e a (obs e.cpu (trace e m a)) ∧
      accessList (obs e.cpu (trace e m a)) = routeData e a (initial m a) ++ retAcc e ∧
      calls e (obs e.cpu (trace e m a)) = [] := by
  obtain ⟨t,h,path,res,frame,zero⟩ :=
    route ha he (initial m a) rfl (funext ha.2.1.memory)
      (Ready.init ha) (beginBank ha.2.1.memory a)
      (ha.2.1.argValues 0 (by change 0 < 3; decide)) (ha.2.1.argValues 1 (by change 1 < 3; decide)) (ha.2.1.argValues 2 (by change 2 < 3; decide))
  obtain ⟨f,ret,closed,hret,same,st,ds,cs,lo⟩ := finish ha h (lastAt _)
  have seen := path.observed (back e (returnAt (initial m a)))
  have last : SafeLog e a (obs t (back e (returnAt (initial m a)))) := by
    apply localSafeLog lo ds
    · intro x hx
      obtain rfl := List.mem_singleton.mp hx
      intro q hq ns
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hq
      exact (ns (returnByte ha i (List.mem_range.mp hi))).elim
    · rw [cs];simp
  refine ⟨f,path.run.append ret,path.close closed,hret,?_,?_,?_,?_,?_⟩
  · rw [st,zero,same];exact res
  · rw [same];exact frame
  · rw [trace,seen];exact (path.good (safeRoute ha he _)).join last
  · rw [trace,seen,accessList,List.flatMap_append]
    exact congr (congrArg List.append path.accesses) ds
  · rw [trace,seen,calls_append,path.silent,cs];rfl

end Lantern.Proofs.X86_64.OnTick
