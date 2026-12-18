import LanternProofs.UpgradeBid
import LanternProofs.X86_64.UpgradeBid.Return

namespace Lantern.Proofs.X86_64.UpgradeBid

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.UpgradeBid
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.UpgradeBid
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


theorem run (ha : admitted e m a) (he : Entry m a) :
    ∃ f, Run e.fetch e.cpu (trace e m a) f ∧ closes 0 (trace e m a) = true ∧
      Returned e f ∧ result m a (f.regs.get .rax).toNat f.mem.read ∧
      (∀ q, ¬Writable a q → f.mem.read q = m q) ∧
      SafeLog e a (obs e.cpu (trace e m a)) ∧
      accessList (obs e.cpu (trace e m a)) = routeData e a ++ retAcc e ∧
      calls e (obs e.cpu (trace e m a)) = [] := by
  obtain ⟨s0,h0,p0,b0,v00,v01,v02⟩ := run0 ha he (Ready.init ha) (Lantern.Reference.UpgradeBid.initial a ha.2.1.memory)
    (ha.2.1.argValues 0 (by change 0 < 3; decide))
    (ha.2.1.argValues 2 (by change 2 < 3; decide))
  obtain ⟨s1,h1,p1,b1,v10,v11,v12⟩ := run1 ha he h0 b0 v00 v01 v02
  obtain ⟨s2,h2,p2,b2,v20,v21,v22⟩ := run2 ha he h1 b1 v10 v11 v12
  obtain ⟨s3,h3,p3,b3,v30,v31,v32⟩ := run3 ha he h2 b2 v20 v21 v22
  obtain ⟨s4,h4,p4,b4,v40,v41,v42⟩ := run4 ha he h3 b3 v30 v31 v32
  obtain ⟨s5,h5,p5,b5,v50,v51,v52⟩ := run5 ha he h4 b4 v40 v41 v42
  obtain ⟨s6,h6,p6,b6,v60,v61,v62⟩ := run6 ha he h5 b5 v50 v51 v52
  obtain ⟨s7,h7,p7,b7,v70,v71,v72⟩ := run7 ha he h6 b6 v60 v61 v62
  obtain ⟨s8,h8,p8,b8,v80,v81,v82⟩ := run8 ha he h7 b7 v70 v71 v72
  obtain ⟨s9,h9,p9,b9,_,v91,_⟩ := run9 ha he h8 b8 v80 v81 v82
  obtain ⟨t,h,p10,b10,zero⟩ := run10 ha he h9 b9 v91
  have path := ((((((((((p0.join p1).join p2).join p3).join p4).join p5).join p6).join p7).join p8).join p9).join p10)
  obtain ⟨res,frame⟩ := b10.finish
  obtain ⟨f,ret,closed,hret,same,st,ds,cs,lo⟩ := finish ha h rfl
  have seen := path.observed (back e 355)
  have last : SafeLog e a (obs t (back e 355)) := by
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
  · rw [trace,routeLog,seen];exact (path.good (safeRoute ha he)).join last
  · rw [trace,routeLog,seen,accessList,List.flatMap_append]
    exact congr (congrArg List.append path.accesses) ds
  · rw [trace,routeLog,seen,calls_append,path.silent,cs];rfl


end Lantern.Proofs.X86_64.UpgradeBid
