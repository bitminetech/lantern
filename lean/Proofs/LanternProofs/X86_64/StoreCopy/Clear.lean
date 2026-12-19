import LanternProofs.StoreResizeSchedule
import LanternProofs.X86_64.StoreCopy.Safe

namespace Lantern.Proofs.X86_64.StoreCopy

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.StoreCopy
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.StoreCopy
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.StoreSize (nodeStride)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {j : Nat}

variable {path : Tape}

theorem clear (ha : admitted e m a) (he : Entry m a) (en : sufficient a)
    (lo : a.count ≤ idx) (fuel : idx+n = a.validators)
    (prg : Progress m a s.mem.read idx)
    (h : Ready e a s (if idx < a.validators then 222 else 247))
    (gr10 : s.regs.get .r10 = addr (a.validators - idx))
    (grdi : s.regs.get .rdi = addr (cell a idx))
    (grax : s.regs.get .rax = addr (0))
    (grcx : s.regs.get .rcx = addr (2^64-1)) :
    ∃ t, Ready e a t 247 ∧
      Segment e s t (eventsLog e a (clearCells n idx)) (eventsData e a (clearCells n idx)) ∧
      Progress m a t.mem.read a.validators := by
  induction n generalizing idx s with
  | zero =>
    rw [ite_eq_right (by omega)] at h
    rw [Nat.add_zero] at fuel
    rw [fuel] at prg
    exact ⟨s,h,⟨.nil _,(by intro x hx;cases hx),rfl,(by intro x hx;cases hx)⟩,prg⟩
  | succ n ih =>
    have hi : idx < a.validators := by omega
    rw [ite_eq_left hi] at h
    obtain ⟨s1,h1,p1,b1,v1_r10,v1_rdi,v1_rax,v1_rcx⟩ := runBlank0 ha he en hi h gr10 grdi grax grcx
    obtain ⟨s2,h2,p2,b2,v2_r10,v2_rdi,v2_rax,v2_rcx⟩ := runBlank1 ha he en hi h1 v1_r10 v1_rdi v1_rax v1_rcx
    obtain ⟨s3,h3,p3,b3,v3_r10,v3_rdi,v3_rax,v3_rcx⟩ := runBlank2 ha he en hi h2 v2_r10 v2_rdi v2_rax v2_rcx
    obtain ⟨s4,h4,p4,b4,v4_r10,v4_rdi,v4_rax,v4_rcx⟩ := runBlank3 ha he en hi h3 v3_r10 v3_rdi v3_rax v3_rcx
    obtain ⟨s5,h5,p5,b5,v5_r10,v5_rdi,v5_rax,v5_rcx⟩ := runNext ha he en hi h4 v4_r10 v4_rdi v4_rax v4_rcx
    have fit : Fits (cell a idx) 32 := by
      have := bounds he
      have := enough en
      unfold Fits cell StoreSize.validatorStride
      omega
    have z := filled fit b1 b2 b3 b4
    have next : Progress m a s5.mem.read (idx+1) := by
      rw [b5];exact prg.push he en lo hi z.1 z.2
    obtain ⟨s6,h6,p6,b6⟩ := ih (idx:=idx+1) (by omega) (by omega) next h5 v5_r10 v5_rdi v5_rax v5_rcx
    exact ⟨s6,h6,p1.join (p2.join (p3.join (p4.join (p5.join (p6))))),b6⟩

theorem complete (ha : admitted e m a) (he : Entry m a) (en : sufficient a)
    (prg : Progress m a s.mem.read a.count)
    (h : Ready e a s 205)
    (gr10 : s.regs.get .r10 = addr (a.validators-a.count))
    (grdi : s.regs.get .rdi = addr (cell a a.count)) :
    ∃ t, Ready e a t 247 ∧
      Segment e s t (eventsLog e a (spare a)) (eventsData e a (spare a)) ∧
      Progress m a t.mem.read a.validators := by
  obtain ⟨s1,h1,p1,b1,v1_r10,v1_rdi⟩ := runCheck ha he en h gr10 grdi
  rw [spare]
  by_cases done : a.count = a.validators
  · rw [ite_eq_left done] at h1 ⊢
    exact ⟨s1,h1,p1,by rw [b1,← done];exact prg⟩
  rw [ite_eq_right done] at h1 ⊢
  obtain ⟨s2,h2,p2,b2,v2_r10,v2_rdi,v2_rax,v2_rcx⟩ := runInit ha he h1 v1_r10 v1_rdi
  have next : Progress m a s2.mem.read a.count := by rw [b2,b1];exact prg
  have lt : a.count < a.validators := by have := en.2.1;omega
  obtain ⟨s3,h3,p3,b3⟩ := clear ha he en (idx:=a.count) (n:=a.validators-a.count)
    (by omega) (by omega) next (by rw [ite_eq_left lt];exact h2) v2_r10 v2_rdi v2_rax v2_rcx
  exact ⟨s3,h3,p1.join (p2.join (p3)),b3⟩

end Lantern.Proofs.X86_64.StoreCopy
