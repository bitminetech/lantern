import LanternProofs.ConsolidationsAgreement
import LanternProofs.ConsolidationsSchedule
import LanternProofs.ConsolidationsFold
import LanternProofs.X86_64.ProcessPendingConsolidations.Traverse

namespace Lantern.Proofs.X86_64.ProcessPendingConsolidations

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.ProcessPendingConsolidations
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.ProcessPendingConsolidations
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)

variable {xs : Array UInt64}
variable {j : Nat}

variable {path : Tape}

theorem route (ha : admitted e m a) (he : Entry m a) {last : EndAt} (sched : Schedule a last path)
    (h : Ready e a s 0) (orig : s.mem.read = m)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (a.config))
    (grdx : s.regs.get .rdx = addr (a.scratch))
    (grcx : s.regs.get .rcx = addr (a.out)) :
    ∃ t, Ready e a t (returnAt last) ∧
      Segment e s t (eventsLog e a (path)) (eventsData e a (path)) ∧
      Unchanged m a t.mem.read ∧
      Result a (t.regs.get .rax).toNat t.mem.read := by
  have read : Progress m a s.mem.read a.balances := by rw [orig];exact Lantern.Proofs.ProcessPendingConsolidations.begin he
  obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rsi,v1_rdx,v1_rcx,v1_r8⟩ := runInit ha he read h grdi grsi grdx grcx
  cases sched with
  | @go k err ys hist =>
    have read1 : Progress m a s1.mem.read a.balances := by rw [b1];exact read
    obtain ⟨s2,h2,p2,b2,xsDone,qDone,output,st⟩ := traverseAll ha he hist (Nat.zero_add _) read1 h1 v1_rdi v1_rsi v1_rdx v1_rcx v1_r8
    exact ⟨s2,h2,p1.join (p2),b2,by rw [st];exact ⟨rfl,k,ys,err,hist,output,xsDone,qDone,agreement he hist⟩⟩

end Lantern.Proofs.X86_64.ProcessPendingConsolidations
