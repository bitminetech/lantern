import LanternProofs.GetBuilderWithdrawals
import LanternProofs.X86_64.GetBuilderWithdrawals.Logs

namespace Lantern.Proofs.X86_64.GetBuilderWithdrawals

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetBuilderWithdrawals
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.GetBuilderWithdrawals
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}

theorem sweep (ha : admitted e m a) (he : Entry m a) (idx n : Nat)
    (bound : idx+n = count a)
    (h : Ready e a s 113) (orig : Bank m a (5 + idx*6) s.mem.read)
    (grdi : s.regs.get .rdi = addr (source a idx))
    (grsi : s.regs.get .rsi = addr (a.first + idx))
    (grdx : s.regs.get .rdx = addr (n))
    (grcx : s.regs.get .rcx = addr (dest a idx))
    (gr9 : s.regs.get .r9 = addr (2^40)) :
    ∃ t, Ready e a t 184 ∧
      Segment e s t (loopLog e a idx n) (loopData e a idx n) ∧
      Result m a (t.regs.get .rax).toNat t.mem.read ∧
      (∀ q, ¬Writable a q → t.mem.read q = m q) := by
  induction n generalizing idx s with
  | zero =>
    rw [loopLog,loopData]
    obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rsi,v1_rdx,v1_rcx,v1_r9⟩ := runTest ha (by have := countLt a;omega) h orig grdi grsi grdx grcx gr9
    rw [ite_eq_left rfl] at h1
    rw [show 5 + idx*6 = total a by unfold total;omega] at b1
    obtain ⟨s2,h2,p2,b2,v2_rax⟩ := runDone ha h1 b1
    refine ⟨s2,h2,p1.join p2,?_,b2.frame⟩
    rw [v2_rax];exact b2.finish he
  | succ n ih =>
    have hi : idx < count a := by omega
    rw [loopLog,loopData]
    obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rsi,v1_rdx,v1_rcx,v1_r9⟩ := runTest ha (by have := countLt a;omega) h orig grdi grsi grdx grcx gr9
    rw [ite_eq_right (Nat.succ_ne_zero _)] at h1
    obtain ⟨s2,h2,p2,b2,v2_rdi,v2_rsi,v2_rdx,v2_rcx,v2_r9⟩ := runPair ha he hi h1 b1 v1_rdi v1_rsi v1_rdx v1_rcx v1_r9
    obtain ⟨s3,h3,p3,b3,v3_rdi,v3_rsi,v3_rdx,v3_rcx,v3_r9⟩ := runBytes ha he hi h2 b2 v2_rdi v2_rsi v2_rdx v2_rcx v2_r9
    obtain ⟨s4,h4,p4,b4,v4_rdi,v4_rsi,v4_rdx,v4_rcx,v4_r9⟩ := runNext ha h3 b3 v3_rdi v3_rsi v3_rdx v3_rcx v3_r9
    rw [show 5 + idx*6+6 = 5+(idx+1)*6 by omega] at b4
    obtain ⟨t,ht,pw,res,frame⟩ := ih (idx+1) (by omega) h4 b4 v4_rdi v4_rsi v4_rdx v4_rcx v4_r9
    exact ⟨t,ht,p1.join (p2.join (p3.join (p4.join pw))),res,frame⟩

end Lantern.Proofs.X86_64.GetBuilderWithdrawals
