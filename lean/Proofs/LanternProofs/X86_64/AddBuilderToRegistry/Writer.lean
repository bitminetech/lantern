import LanternProofs.AddBuilderScan
import LanternProofs.AddBuilderToRegistry
import LanternProofs.X86_64.AddBuilderToRegistry.Logs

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

theorem writer (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a s 94) (bank : Bank m a 0 s.mem.read)
    (grsi : s.regs.get .rsi = addr (a.key))
    (grdx : s.regs.get .rdx = addr (a.version))
    (grcx : s.regs.get .rcx = addr (a.recipient))
    (gr8 : s.regs.get .r8 = addr (a.amount))
    (gr9 : s.regs.get .r9 = addr (a.slot))
    (grax : s.regs.get .rax = addr (target m a)) :
    ∃ t, Ready e a t 363 ∧
      Segment e s t (writeLog e m a) (writeData e m a) ∧
      result m a (t.regs.get .rax).toNat t.mem.read ∧
      (∀ q, ¬Writable a q → t.mem.read q = m q) := by
  obtain ⟨s0,h0,p0,b0,v0_rsi,v0_rdx,v0_rcx,v0_r8,v0_r9,v0_rax⟩ := run0 ha he h bank grsi grdx grcx gr8 gr9 grax
  obtain ⟨s1,h1,p1,b1,v1_rdx,v1_rcx,v1_r8,v1_r9,v1_rax⟩ := run1 ha he h0 b0 v0_rsi v0_rdx v0_rcx v0_r8 v0_r9 v0_rax
  obtain ⟨s2,h2,p2,b2,v2_rcx,v2_r8,v2_r9,v2_rax⟩ := run2 ha he h1 b1 v1_rdx v1_rcx v1_r8 v1_r9 v1_rax
  obtain ⟨s3,h3,p3,b3,v3_rcx,v3_r8,v3_r9,v3_rax⟩ := run3 ha he h2 b2 v2_rcx v2_r8 v2_r9 v2_rax
  obtain ⟨s4,h4,p4,b4,v4_rcx,v4_r8,v4_r9,v4_rax⟩ := run4 ha he h3 b3 v3_rcx v3_r8 v3_r9 v3_rax
  obtain ⟨s5,h5,p5,b5,v5_rcx,v5_r8,v5_r9,v5_rax⟩ := run5 ha he h4 b4 v4_rcx v4_r8 v4_r9 v4_rax
  obtain ⟨s6,h6,p6,b6,v6_rcx,v6_r8,v6_r9,v6_rax⟩ := run6 ha he h5 b5 v5_rcx v5_r8 v5_r9 v5_rax
  obtain ⟨s7,h7,p7,b7,v7_r8,v7_r9,v7_rax⟩ := run7 ha he h6 b6 v6_rcx v6_r8 v6_r9 v6_rax
  obtain ⟨s8,h8,p8,b8,v8_r9,v8_rax⟩ := run8 ha he h7 b7 v7_r8 v7_r9 v7_rax
  obtain ⟨s9,h9,p9,b9,zero⟩ := run9 ha he h8 b8 v8_r9 v8_rax
  have path := (((((((((p0.join p1).join p2).join p3).join p4).join p5).join p6).join p7).join p8).join p9)
  refine ⟨s9,h9,path,?_,b9.frame he⟩
  rw [zero]
  exact b9.finish he

end Lantern.Proofs.X86_64.AddBuilderToRegistry
