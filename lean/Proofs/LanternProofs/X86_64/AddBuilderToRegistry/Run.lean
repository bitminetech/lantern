import LanternProofs.X86_64.AddBuilderToRegistry.Scan
import LanternProofs.AddBuilderScan
import LanternProofs.AddBuilderToRegistry
import LanternProofs.X86_64.AddBuilderToRegistry.Return

namespace Lantern.Proofs.X86_64.AddBuilderToRegistry

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.AddBuilderToRegistry
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.AddBuilderToRegistry
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}

theorem run (ha : admitted e m a) (he : Entry m a) :
    ∃ f, Run e.fetch e.cpu (trace e m a) f ∧ closes 0 (trace e m a) = true ∧
      Returned e f ∧ result m a (f.regs.get .rax).toNat f.mem.read ∧
      (∀ q, ¬Writable a q → f.mem.read q = m q) ∧
      SafeLog e a (obs e.cpu (trace e m a)) ∧
      accessList (obs e.cpu (trace e m a)) = routeData e m a ++ retAcc e ∧
      calls e (obs e.cpu (trace e m a)) = [] := by
  obtain ⟨s0,h0,p0,b0,v0_rdi,v0_rsi,v0_rdx,v0_rcx,v0_r8,v0_r9,v0_rax,v0_r11,v0_r10⟩ := runInit ha he (Ready.init ha) (funext ha.2.1.memory)
      (ha.2.1.argValues 0 (by change 0 < 6; decide))
      (ha.2.1.argValues 1 (by change 1 < 6; decide))
      (ha.2.1.argValues 2 (by change 2 < 6; decide))
      (ha.2.1.argValues 3 (by change 3 < 6; decide))
      (ha.2.1.argValues 4 (by change 4 < 6; decide))
      (ha.2.1.argValues 5 (by change 5 < 6; decide))
  obtain ⟨t,h,steps,res,frame⟩ :=
    scan ha he 0 a.count (Nat.zero_add _) he.indexEq h0 b0 v0_rdi v0_rsi v0_rdx v0_rcx v0_r8 v0_r9 v0_rax v0_r11 v0_r10
  have path := p0.join steps
  obtain ⟨f,ret,closed,hret,same,st,ds,cs,lo⟩ := finish ha h (lastAt m a)
  have seen := path.observed (retLog e (returnAt m a))
  have last : SafeLog e a (obs t (retLog e (returnAt m a))) := by
    apply localSafeLog lo ds
    · intro x hx
      obtain rfl := List.mem_singleton.mp hx
      intro q hq ns
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hq
      exact (ns (returnByte ha i (List.mem_range.mp hi))).elim
    · rw [cs];simp
  refine ⟨f,path.run.append ret,path.close closed,hret,?_,?_,?_,?_,?_⟩
  · rw [st,same];exact res
  · rw [same];exact frame
  · rw [trace,routeLog,seen];exact (path.good (safeRoute ha he)).join last
  · rw [trace,routeLog,seen,accessList,List.flatMap_append]
    exact congr (congrArg List.append path.accesses) ds
  · rw [trace,routeLog,seen,calls_append,path.silent,cs];rfl


end Lantern.Proofs.X86_64.AddBuilderToRegistry
