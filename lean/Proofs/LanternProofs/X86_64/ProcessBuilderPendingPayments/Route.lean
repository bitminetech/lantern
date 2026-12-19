import LanternProofs.BuilderPaymentsSchedule
import LanternProofs.BuilderPaymentsRotation
import LanternProofs.X86_64.ProcessBuilderPendingPayments.Traverse

namespace Lantern.Proofs.X86_64.ProcessBuilderPendingPayments

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.ProcessBuilderPendingPayments
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.ProcessBuilderPendingPayments
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)

variable {acc : Nat}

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
      Result m a (t.regs.get .rax).toNat t.mem.read := by
  cases sched
  unfold routePlan
  obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rcx,v1_r9,v1_r10,v1_rdx⟩ := runRoom ha he orig h grdi grsi grdx grcx
  by_cases c1 : room a < 40*slots a
  · rw [ite_eq_left c1] at h1
    have no : ¬sufficient a := by unfold sufficient;omega
    rw [ite_eq_right no,ite_eq_left c1]
    obtain ⟨s2,h2,p2,b2,v2_rax⟩ := runShort ha h1
    have o2 : s2.mem.read = m := by rw [b2,b1,orig]
    exact ⟨s2,h2,p1.join (p2),fun _ _ => congrFun o2 _,by rw [Result,ite_eq_right no,v2_rax];exact ⟨rfl,o2⟩⟩
  rw [ite_eq_right c1] at h1
  rw [ite_eq_right c1]
  have o1 : s1.mem.read = m := by rw [b1,orig]
  obtain ⟨s2,h2,p2,b2,v2_rdi,v2_rcx,v2_r9,v2_r10,v2_r8⟩ := runScratch ha he o1 h1 v1_rdi v1_rcx v1_r9 v1_r10 v1_rdx
  by_cases c2 : a.capacity < need a
  · rw [ite_eq_left c2] at h2
    have no : ¬sufficient a := by unfold sufficient;omega
    rw [ite_eq_right no,ite_eq_left c2]
    obtain ⟨s3,h3,p3,b3,v3_rax⟩ := runShort ha h2
    have o3 : s3.mem.read = m := by rw [b3,b2,b1,orig]
    exact ⟨s3,h3,p1.join (p2.join (p3)),fun _ _ => congrFun o3 _,by rw [Result,ite_eq_right no,v3_rax];exact ⟨rfl,o3⟩⟩
  rw [ite_eq_right c2] at h2
  have en : sufficient a := by unfold sufficient;omega
  rw [ite_eq_left en,ite_eq_right c2]
  have o2 : s2.mem.read = m := by rw [b2,b1,orig]
  obtain ⟨s3,h3,p3,b3,v3_rdi,v3_rcx,v3_r9,v3_r10,v3_r8,v3_rsi,v3_rdx,v3_r11⟩ := runInit ha he o2 h2 v2_rdi v2_rcx v2_r9 v2_r10 v2_r8
  have o3 : s3.mem.read = m := by rw [b3,b2,b1,orig]
  obtain ⟨s4,h4,p4,b4,res⟩ := traverseAll ha he en (Nat.zero_add _) (acc:=0) (by decide) (Nat.zero_add _) o3 h3 v3_rdi v3_rcx v3_r9 v3_r10 v3_r8 v3_rsi v3_rdx v3_r11
  exact ⟨s4,h4,p1.join (p2.join (p3.join (p4))),b4,res⟩

end Lantern.Proofs.X86_64.ProcessBuilderPendingPayments
