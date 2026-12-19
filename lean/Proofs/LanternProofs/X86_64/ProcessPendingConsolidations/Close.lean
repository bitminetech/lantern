import LanternProofs.ConsolidationsSchedule
import LanternProofs.ConsolidationsFold
import LanternProofs.X86_64.ProcessPendingConsolidations.Copy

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

theorem closeAll (ha : admitted e m a) (he : Entry m a)
    (read : Progress m a s.mem.read xs) (le : idx ≤ a.count)
    (h : Ready e a s 154)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (ticket a idx))
    (grdx : s.regs.get .rdx = addr (a.count - idx))
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr8 : s.regs.get .r8 = addr (following a)) :
    ∃ t, Ready e a t 225 ∧
      Segment e s t (eventsLog e a (Lantern.Proofs.ProcessPendingConsolidations.close a idx)) (eventsData e a (Lantern.Proofs.ProcessPendingConsolidations.close a idx)) ∧
      Unchanged m a t.mem.read ∧
      Stored a xs t.mem.read ∧
      Remaining a idx t.mem.read ∧
      HoldsU64 t.mem.read a.out 0 ∧
      t.regs.get .rax = addr (0) := by
  obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rsi,v1_rdx,v1_rcx,v1_r8⟩ := runFinish ha he read h grdi grsi grdx grcx gr8
  unfold Lantern.Proofs.ProcessPendingConsolidations.close
  by_cases c1 : a.count - idx = a.count
  · rw [ite_eq_left c1] at h1
    rw [ite_eq_left c1]
    obtain ⟨s2,h2,p2,b2,v2_rax⟩ := runDone ha he h1 v1_rcx
    rw [b1] at b2
    have hz : idx = 0 := by omega
    subst idx
    obtain ⟨stored,remq,fr⟩ := Lantern.Proofs.ProcessPendingConsolidations.finish he read.stored (read.remaining he) read.frame b2
    exact ⟨s2,h2,p1.join (p2),fr,stored,remq,⟨b2.value ▸ GetEligibleValidatorIndices.u64At_lt _ _,b2.value⟩,v2_rax⟩
  rw [ite_eq_right c1] at h1
  rw [ite_eq_right c1]
  obtain ⟨s2,h2,p2,b2,v2_rdi,v2_rsi,v2_rdx,v2_rcx,v2_r8⟩ := runCount ha he h1 v1_rdi v1_rsi v1_rdx v1_rcx v1_r8
  rw [b1] at b2
  obtain ⟨sh,load⟩ := startShift he read (by omega) le b2
  obtain ⟨s3,h3,p3,b3,v3_rdi,v3_rsi,v3_rdx,v3_rcx⟩ := runCompact ha he load h2 v2_rdi v2_rsi v2_rdx v2_rcx v2_r8
  rw [← b3] at sh
  obtain ⟨s4,h4,p4,b4,xsDone,qDone,output,st⟩ := copyAll (n:=a.count - idx) ha he sh (by omega) h3 v3_rdi v3_rsi v3_rdx v3_rcx
  exact ⟨s4,h4,p1.join (p2.join (p3.join (p4))),b4,xsDone,qDone,output,st⟩

end Lantern.Proofs.X86_64.ProcessPendingConsolidations
