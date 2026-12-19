import LanternProofs.BuilderPaymentsSchedule
import LanternProofs.BuilderPaymentsRotation
import LanternProofs.X86_64.ProcessBuilderPendingPayments.Logs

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

theorem copyAll (ha : admitted e m a) (he : Entry m a) (en : sufficient a)
    (hpr : Progress m a s.mem.read idx) (hi : idx < slots a) (yes : accepted a idx = true)
    (h : Ready e a s 226)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (pay a (7 * idx)))
    (grdx : s.regs.get .rdx = addr (slots a - idx))
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr8 : s.regs.get .r8 = addr (quorum a))
    (gr9 : s.regs.get .r9 = addr (entryAt a (a.count+(indices a idx).length)))
    (gr10 : s.regs.get .r10 = addr (a.count+(indices a idx).length)) :
    ∃ t, Ready e a t 273 ∧
      Segment e s t (eventsLog e a (copying idx (indices a idx).length)) (eventsData e a (copying idx (indices a idx).length)) ∧
      Progress m a t.mem.read (idx+1) ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rsi = addr (pay a (7 * idx)) ∧
      t.regs.get .rdx = addr (slots a - idx) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .r8 = addr (quorum a) ∧
      t.regs.get .r9 = addr (entryAt a (a.count+(indices a (idx+1)).length)) ∧
      t.regs.get .r10 = addr (a.count+(indices a (idx+1)).length) := by
  have hk := Nat.lt_of_le_of_lt (lengthLe a idx) hi
  have cp0 := hpr.start
  obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rsi,v1_rdx,v1_rcx,v1_r8,v1_r9,v1_r10,v1_rax⟩ := runTake0 ha he (cp0.words _ (by omega)) hi h grdi grsi grdx grcx gr8 gr9 gr10
  obtain ⟨s2,h2,p2,b2,v2_rdi,v2_rsi,v2_rdx,v2_rcx,v2_r8,v2_r9,v2_r10⟩ := runPut0 ha he en hk h1 v1_rdi v1_rsi v1_rdx v1_rcx v1_r8 v1_r9 v1_r10 v1_rax
  rw [b1] at b2
  have cp1 := cp0.push he en hi (by decide) b2
  obtain ⟨s3,h3,p3,b3,v3_rdi,v3_rsi,v3_rdx,v3_rcx,v3_r8,v3_r9,v3_r10,v3_rax⟩ := runTake1 ha he (cp1.words _ (by omega)) hi h2 v2_rdi v2_rsi v2_rdx v2_rcx v2_r8 v2_r9 v2_r10
  obtain ⟨s4,h4,p4,b4,v4_rdi,v4_rsi,v4_rdx,v4_rcx,v4_r8,v4_r9,v4_r10⟩ := runPut1 ha he en hk h3 v3_rdi v3_rsi v3_rdx v3_rcx v3_r8 v3_r9 v3_r10 v3_rax
  rw [b3] at b4
  have cp2 := cp1.push he en hi (by decide) b4
  obtain ⟨s5,h5,p5,b5,v5_rdi,v5_rsi,v5_rdx,v5_rcx,v5_r8,v5_r9,v5_r10,v5_rax⟩ := runTake2 ha he (cp2.words _ (by omega)) hi h4 v4_rdi v4_rsi v4_rdx v4_rcx v4_r8 v4_r9 v4_r10
  obtain ⟨s6,h6,p6,b6,v6_rdi,v6_rsi,v6_rdx,v6_rcx,v6_r8,v6_r9,v6_r10⟩ := runPut2 ha he en hk h5 v5_rdi v5_rsi v5_rdx v5_rcx v5_r8 v5_r9 v5_r10 v5_rax
  rw [b5] at b6
  have cp3 := cp2.push he en hi (by decide) b6
  obtain ⟨s7,h7,p7,b7,v7_rdi,v7_rsi,v7_rdx,v7_rcx,v7_r8,v7_r9,v7_r10,v7_rax⟩ := runTake3 ha he (cp3.words _ (by omega)) hi h6 v6_rdi v6_rsi v6_rdx v6_rcx v6_r8 v6_r9 v6_r10
  obtain ⟨s8,h8,p8,b8,v8_rdi,v8_rsi,v8_rdx,v8_rcx,v8_r8,v8_r9,v8_r10⟩ := runPut3 ha he en hk h7 v7_rdi v7_rsi v7_rdx v7_rcx v7_r8 v7_r9 v7_r10 v7_rax
  rw [b7] at b8
  have cp4 := cp3.push he en hi (by decide) b8
  obtain ⟨s9,h9,p9,b9,v9_rdi,v9_rsi,v9_rdx,v9_rcx,v9_r8,v9_r9,v9_r10,v9_rax⟩ := runTake4 ha he (cp4.words _ (by omega)) hi h8 v8_rdi v8_rsi v8_rdx v8_rcx v8_r8 v8_r9 v8_r10
  obtain ⟨s10,h10,p10,b10,v10_rdi,v10_rsi,v10_rdx,v10_rcx,v10_r8,v10_r9,v10_r10⟩ := runPut4 ha he en hk h9 v9_rdi v9_rsi v9_rdx v9_rcx v9_r8 v9_r9 v9_r10 v9_rax
  rw [b9] at b10
  have cp5 := cp4.push he en hi (by decide) b10
  obtain ⟨s11,h11,p11,b11,v11_rdi,v11_rsi,v11_rdx,v11_rcx,v11_r8,v11_r9,v11_r10⟩ := runAdvance ha he hi h10 v10_rdi v10_rsi v10_rdx v10_rcx v10_r8 v10_r9 v10_r10
  have nx := cp5.finish yes
  rw [← b11] at nx
  rw [selected yes,List.length_append,List.length_singleton]
  exact ⟨s11,h11,p1.join (p2.join (p3.join (p4.join (p5.join (p6.join (p7.join (p8.join (p9.join (p10.join (p11)))))))))),nx,v11_rdi,v11_rsi,v11_rdx,v11_rcx,v11_r8,v11_r9,v11_r10⟩

end Lantern.Proofs.X86_64.ProcessBuilderPendingPayments
