import LanternProofs.ConsolidationsSchedule
import LanternProofs.ConsolidationsFold
import LanternProofs.X86_64.ProcessPendingConsolidations.Logs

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

theorem copyAll (ha : admitted e m a) (he : Entry m a)
    (sh : Shifting m a xs k j s.mem.read) (fuel : k+j+n = a.count)
    (h : Ready e a s 183)
    (grdi : s.regs.get .rdi = addr (ticket a j))
    (grsi : s.regs.get .rsi = addr (ticket a (k+j)))
    (grdx : s.regs.get .rdx = addr (a.count-(k+j)))
    (grcx : s.regs.get .rcx = addr (a.out)) :
    ∃ t, Ready e a t 225 ∧
      Segment e s t (eventsLog e a (shifting n (k+j) j)) (eventsData e a (shifting n (k+j) j)) ∧
      Unchanged m a t.mem.read ∧
      Stored a xs t.mem.read ∧
      Remaining a k t.mem.read ∧
      HoldsU64 t.mem.read a.out 0 ∧
      t.regs.get .rax = addr (0) := by
  induction n generalizing j s with
  | zero =>
    obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rsi,v1_rdx,v1_rcx⟩ := runCopyTest ha he h grdi grsi grdx grcx
    rw [ite_eq_left (by omega)] at h1
    obtain ⟨s2,h2,p2,b2,v2_rax⟩ := runDone ha he h1 v1_rcx
    rw [b1] at b2
    obtain ⟨stored,remq,fr⟩ := Lantern.Proofs.ProcessPendingConsolidations.finish he sh.stored (sh.finish he (by omega)) sh.frame b2
    exact ⟨s2,h2,p1.join (p2),fr,stored,remq,⟨b2.value ▸ GetEligibleValidatorIndices.u64At_lt _ _,b2.value⟩,v2_rax⟩
  | succ n ih =>
    have hi : k+j < a.count := by omega
    have hj : j < a.count := by omega
    obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rsi,v1_rdx,v1_rcx⟩ := runCopyTest ha he h grdi grsi grdx grcx
    rw [ite_eq_right (by omega)] at h1
    have load : u64At s1.mem.read (ticket a (k+j)) = src a (k+j) := by rw [b1];exact (sh.unread _ (Nat.le_refl _) hi).1
    obtain ⟨s2,h2,p2,b2,v2_rdi,v2_rsi,v2_rdx,v2_rcx,v2_rax⟩ := runReadSource ha he load hi h1 v1_rdi v1_rsi v1_rdx v1_rcx
    obtain ⟨s3,h3,p3,b3,v3_rdi,v3_rsi,v3_rdx,v3_rcx⟩ := runPutSource ha he hj h2 v2_rdi v2_rsi v2_rdx v2_rcx v2_rax
    rw [b2,b1] at b3
    obtain ⟨s4,h4,p4,b4,v4_rdi,v4_rsi,v4_rdx,v4_rcx,v4_rax⟩ := runReadTarget ha he (sh.second he hi b3) hi h3 v3_rdi v3_rsi v3_rdx v3_rcx
    obtain ⟨s5,h5,p5,b5,v5_rdi,v5_rsi,v5_rdx,v5_rcx⟩ := runPutTarget ha he hj h4 v4_rdi v4_rsi v4_rdx v4_rcx v4_rax
    obtain ⟨s6,h6,p6,b6,v6_rdi,v6_rsi,v6_rdx,v6_rcx⟩ := runBump ha he hi h5 v5_rdi v5_rsi v5_rdx v5_rcx
    rw [b4] at b5
    have nx := sh.push he hi b3 b5
    rw [← b6] at nx
    obtain ⟨s7,h7,p7,b7,xsDone,qDone,output,st⟩ := ih nx (by omega) h6 v6_rdi v6_rsi v6_rdx v6_rcx
    exact ⟨s7,h7,p1.join (p2.join (p3.join (p4.join (p5.join (p6.join (p7)))))),b7,xsDone,qDone,output,st⟩

end Lantern.Proofs.X86_64.ProcessPendingConsolidations
