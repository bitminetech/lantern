import LanternProofs.AddBuilderScan
import LanternProofs.AddBuilderToRegistry
import LanternProofs.X86_64.AddBuilderToRegistry.Writer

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

open GetIndexForNewBuilder (findRem)

theorem scan (ha : admitted e m a) (he : Entry m a) (idx n : Nat)
    (bound : idx+n = a.count) (found : index m a = findRem m a.scan idx n)
    (h : Ready e a s 25) (orig : s.mem.read = m)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (a.key))
    (grdx : s.regs.get .rdx = addr (a.version))
    (grcx : s.regs.get .rcx = addr (a.recipient))
    (gr8 : s.regs.get .r8 = addr (a.amount))
    (gr9 : s.regs.get .r9 = addr (a.slot))
    (grax : s.regs.get .rax = addr (pos a idx))
    (gr11 : s.regs.get .r11 = addr (now m a))
    (gr10 : s.regs.get .r10 = addr (n)) :
    ∃ t, Ready e a t (returnAt m a) ∧
      Segment e s t (scanLog e m a idx n) (scanData e m a idx n) ∧
      result m a (t.regs.get .rax).toNat t.mem.read ∧
      (∀ q, ¬Writable a q → t.mem.read q = m q) := by
  induction n generalizing idx s with
  | zero =>
    rw [findRem] at found
    have eq : idx = a.count := by omega
    subst eq
    rw [scanLog,scanData]
    obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rsi,v1_rdx,v1_rcx,v1_r8,v1_r9,v1_rax,v1_r11,v1_r10⟩ := runTest ha (by have := incLt he;omega) h orig grdi grsi grdx grcx gr8 gr9 grax gr11 gr10
    rw [ite_eq_left rfl] at h1
    obtain ⟨s2,h2,p2,b2,v2_rdi,v2_rsi,v2_rdx,v2_rcx,v2_r8,v2_r9,v2_rax⟩ := runRoom ha he h1 b1 v1_rdi v1_rsi v1_rdx v1_rcx v1_r8 v1_r9 v1_rax
    by_cases ok : enough m a
    · rw [ite_eq_right ((canAppend found).mp ok)] at h2
      rw [returnAt,ite_eq_left ok,ite_eq_left ok,ite_eq_left ok]
      have same : pos a a.count = target m a := by rw [target,found]
      rw [same] at v2_rax
      obtain ⟨s3,h3,p3,b3,v3_rsi,v3_rdx,v3_rcx,v3_r8,v3_r9,v3_rax⟩ := runExtend ha he found ok h2 b2 v2_rdi v2_rsi v2_rdx v2_rcx v2_r8 v2_r9 v2_rax
      obtain ⟨t,ht,pw,res,frame⟩ := writer ha he h3 b3 v3_rsi v3_rdx v3_rcx v3_r8 v3_r9 v3_rax
      exact ⟨t,ht,p1.join (p2.join (p3.join pw)),res,frame⟩
    · rw [ite_eq_left (show gap a < 96 from by exact Decidable.byContradiction (fun h => ok ((canAppend found).mpr h)))] at h2
      rw [returnAt,ite_eq_right ok,ite_eq_right ok,ite_eq_right ok]
      obtain ⟨s3,h3,p3,b3,v3_rax⟩ := runFail ha h2 b2
      refine ⟨s3,h3,p1.join (p2.join p3),?_,fun q _ => congrFun b3 q⟩
      rw [v3_rax,result,ite_eq_right ok]
      exact ⟨rfl,b3⟩
  | succ n ih =>
    have hi : idx < a.count := by omega
    rw [scanStep he] at found
    rw [scanLog,scanData]
    obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rsi,v1_rdx,v1_rcx,v1_r8,v1_r9,v1_rax,v1_r11,v1_r10⟩ := runTest ha (by have := incLt he;omega) h orig grdi grsi grdx grcx gr8 gr9 grax gr11 gr10
    rw [ite_eq_right (Nat.succ_ne_zero _)] at h1
    obtain ⟨s2,h2,p2,b2,v2_rdi,v2_rsi,v2_rdx,v2_rcx,v2_r8,v2_r9,v2_rax,v2_r11,v2_r10⟩ := runDue ha he hi h1 b1 v1_rdi v1_rsi v1_rdx v1_rcx v1_r8 v1_r9 v1_rax v1_r11 v1_r10
    by_cases late : now m a < due m a idx
    · rw [ite_eq_left late] at h2
      rw [ite_eq_left late,ite_eq_left late]
      rw [ite_eq_right (by omega)] at found
      obtain ⟨s4,h4,p4,b4,v4_rdi,v4_rsi,v4_rdx,v4_rcx,v4_r8,v4_r9,v4_rax,v4_r11,v4_r10⟩ := runNext ha h2 b2 v2_rdi v2_rsi v2_rdx v2_rcx v2_r8 v2_r9 v2_rax v2_r11 v2_r10
      obtain ⟨t,ht,pw,res,frame⟩ := ih (idx+1) (by omega) found h4 b4 v4_rdi v4_rsi v4_rdx v4_rcx v4_r8 v4_r9 v4_rax v4_r11 v4_r10
      exact ⟨t,ht,p1.join (p2.join (p4.join pw)),res,frame⟩
    · rw [ite_eq_right late] at h2
      rw [ite_eq_right late,ite_eq_right late]
      obtain ⟨s3,h3,p3,b3,v3_rdi,v3_rsi,v3_rdx,v3_rcx,v3_r8,v3_r9,v3_rax,v3_r11,v3_r10⟩ := runBalance ha he hi h2 b2 v2_rdi v2_rsi v2_rdx v2_rcx v2_r8 v2_r9 v2_rax v2_r11 v2_r10
      by_cases empty : funds m a idx = 0
      · rw [ite_eq_left empty] at h3
        rw [ite_eq_left (And.intro (Nat.le_of_not_gt late) empty)] at found
        have bank := reuse he (show index m a < a.count by omega)
        rw [returnAt,ite_eq_left bank.ready,ite_eq_left empty,ite_eq_left empty]
        have bank3 : Bank m a 0 s3.mem.read := by rw [b3];exact bank
        rw [show pos a idx = target m a by rw [target,found]] at v3_rax
        obtain ⟨t,ht,pw,res,frame⟩ := writer ha he h3 bank3 v3_rsi v3_rdx v3_rcx v3_r8 v3_r9 v3_rax
        exact ⟨t,ht,p1.join (p2.join (p3.join pw)),res,frame⟩
      · rw [ite_eq_right empty] at h3
        rw [ite_eq_right empty,ite_eq_right empty]
        rw [ite_eq_right (by omega)] at found
        obtain ⟨s4,h4,p4,b4,v4_rdi,v4_rsi,v4_rdx,v4_rcx,v4_r8,v4_r9,v4_rax,v4_r11,v4_r10⟩ := runNext ha h3 b3 v3_rdi v3_rsi v3_rdx v3_rcx v3_r8 v3_r9 v3_rax v3_r11 v3_r10
        obtain ⟨t,ht,pw,res,frame⟩ := ih (idx+1) (by omega) found h4 b4 v4_rdi v4_rsi v4_rdx v4_rcx v4_r8 v4_r9 v4_rax v4_r11 v4_r10
        exact ⟨t,ht,p1.join (p2.join (p3.join (p4.join pw))),res,frame⟩

end Lantern.Proofs.X86_64.AddBuilderToRegistry
