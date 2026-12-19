import LanternProofs.ParticipationMatching
import LanternProofs.GetUnslashedParticipatingIndices
import LanternProofs.X86_64.GetUnslashedParticipatingIndices.Traverse

namespace Lantern.Proofs.X86_64.GetUnslashedParticipatingIndices

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetUnslashedParticipatingIndices
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.GetUnslashedParticipatingIndices
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {j : Nat}


variable {path : Tape}

theorem route (ha : admitted e m a) (he : Entry m a) {last : EndAt} (sched : Schedule m a last path)
    (h : Ready e a s 0) (orig : s.mem.read = m)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (a.bitPtr))
    (grdx : s.regs.get .rdx = addr (a.epochPtr))
    (grcx : s.regs.get .rcx = addr (a.scratch))
    (gr8 : s.regs.get .r8 = addr (a.out)) :
    ∃ t, Ready e a t (returnAt last) ∧
      Segment e s t (eventsLog e a (path)) (eventsData e a (path)) ∧
      Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a t.mem.read ∧
      Result m a (t.regs.get .rax).toNat t.mem.read := by
  have read : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s.mem.read := fun q _ => congrFun orig q
  obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rsi,v1_rdx,v1_rcx,v1_r8,v1_r9,v1_rax⟩ := runRoom ha he read h grdi grsi grdx grcx gr8
  have read1 : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s1.mem.read := by rw [b1];exact read
  cases sched with
  | roomFail bad =>
    rw [ite_eq_left bad] at h1
    have no : ¬enough a := fun h => (Nat.not_lt.mpr h.1) bad
    obtain ⟨s9,h9,p9,b9,v9_rax⟩ := runShort ha h1
    have same : s9.mem.read = m := by rw [b9,b1,orig]
    have frame : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s9.mem.read := fun q _ => congrFun same q
    refine ⟨s9,h9,p1.join (p9),frame,⟨?_,fun _ hs => Lantern.Reference.GetUnslashedParticipatingIndices.agreement he hs⟩⟩
    rw [ite_eq_right no,v9_rax]
    exact ⟨rfl,same⟩
  | short room bad =>
    rw [ite_eq_right (Nat.not_lt.mpr room)] at h1
    obtain ⟨s2,h2,p2,b2,v2_rdi,v2_rsi,v2_rdx,v2_rcx,v2_r8,v2_r9⟩ := runScratch ha he read1 h1 v1_rdi v1_rsi v1_rdx v1_rcx v1_r8 v1_r9 v1_rax
    have read2 : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s2.mem.read := by rw [b2,b1];exact read
    rw [ite_eq_left bad] at h2
    have no : ¬enough a := fun h => (Nat.not_lt.mpr h.2) bad
    obtain ⟨s9,h9,p9,b9,v9_rax⟩ := runShort ha h2
    have same : s9.mem.read = m := by rw [b9,b2,b1,orig]
    have frame : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s9.mem.read := fun q _ => congrFun same q
    refine ⟨s9,h9,p1.join (p2.join (p9)),frame,⟨?_,fun _ hs => Lantern.Reference.GetUnslashedParticipatingIndices.agreement he hs⟩⟩
    rw [ite_eq_right no,v9_rax]
    exact ⟨rfl,same⟩
  | zero en ne hz =>
    rw [ite_eq_right (Nat.not_lt.mpr en.1)] at h1
    obtain ⟨s2,h2,p2,b2,v2_rdi,v2_rsi,v2_rdx,v2_rcx,v2_r8,v2_r9⟩ := runScratch ha he read1 h1 v1_rdi v1_rsi v1_rdx v1_rcx v1_r8 v1_r9 v1_rax
    have read2 : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s2.mem.read := by rw [b2,b1];exact read
    rw [ite_eq_right (Nat.not_lt.mpr en.2)] at h2
    obtain ⟨s3,h3,p3,b3,v3_rdi,v3_rdx,v3_rcx,v3_r8,v3_r9,v3_rax⟩ := runEpoch ha he read2 h2 v2_rdi v2_rsi v2_rdx v2_rcx v2_r8 v2_r9
    have read3 : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s3.mem.read := by rw [b3,b2,b1];exact read
    rw [ite_eq_right ne] at h3
    obtain ⟨s4,h4,p4,b4,v4_rdi,v4_rdx,v4_rcx,v4_r8,v4_r9,v4_rax⟩ := runZero ha he h3 v3_rdi v3_rdx v3_rcx v3_r8 v3_r9 v3_rax
    have read4 : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s4.mem.read := by rw [b4,b3,b2,b1];exact read
    rw [ite_eq_left hz] at h4
    have no : ¬recent a := by unfold recent;omega
    obtain ⟨s9,h9,p9,b9,v9_rax⟩ := runInvalid ha h4
    have same : s9.mem.read = m := by rw [b9,b4,b3,b2,b1,orig]
    have frame : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s9.mem.read := fun q _ => congrFun same q
    refine ⟨s9,h9,p1.join (p2.join (p3.join (p4.join (p9)))),frame,⟨?_,fun _ hs => Lantern.Reference.GetUnslashedParticipatingIndices.agreement he hs⟩⟩
    rw [ite_eq_left en,ite_eq_right no,v9_rax]
    exact ⟨rfl,same⟩
  | invalid en ne nz old =>
    rw [ite_eq_right (Nat.not_lt.mpr en.1)] at h1
    obtain ⟨s2,h2,p2,b2,v2_rdi,v2_rsi,v2_rdx,v2_rcx,v2_r8,v2_r9⟩ := runScratch ha he read1 h1 v1_rdi v1_rsi v1_rdx v1_rcx v1_r8 v1_r9 v1_rax
    have read2 : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s2.mem.read := by rw [b2,b1];exact read
    rw [ite_eq_right (Nat.not_lt.mpr en.2)] at h2
    obtain ⟨s3,h3,p3,b3,v3_rdi,v3_rdx,v3_rcx,v3_r8,v3_r9,v3_rax⟩ := runEpoch ha he read2 h2 v2_rdi v2_rsi v2_rdx v2_rcx v2_r8 v2_r9
    have read3 : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s3.mem.read := by rw [b3,b2,b1];exact read
    rw [ite_eq_right ne] at h3
    obtain ⟨s4,h4,p4,b4,v4_rdi,v4_rdx,v4_rcx,v4_r8,v4_r9,v4_rax⟩ := runZero ha he h3 v3_rdi v3_rdx v3_rcx v3_r8 v3_r9 v3_rax
    have read4 : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s4.mem.read := by rw [b4,b3,b2,b1];exact read
    rw [ite_eq_right nz] at h4
    obtain ⟨s5,h5,p5,b5,v5_rdi,v5_rdx,v5_rcx,v5_r8,v5_r9⟩ := runPrevious ha he nz h4 v4_rdi v4_rdx v4_rcx v4_r8 v4_r9 v4_rax
    have read5 : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s5.mem.read := by rw [b5,b4,b3,b2,b1];exact read
    rw [ite_eq_left old] at h5
    have no : ¬recent a := by unfold recent;omega
    obtain ⟨s9,h9,p9,b9,v9_rax⟩ := runInvalid ha h5
    have same : s9.mem.read = m := by rw [b9,b5,b4,b3,b2,b1,orig]
    have frame : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s9.mem.read := fun q _ => congrFun same q
    refine ⟨s9,h9,p1.join (p2.join (p3.join (p4.join (p5.join (p9))))),frame,⟨?_,fun _ hs => Lantern.Reference.GetUnslashedParticipatingIndices.agreement he hs⟩⟩
    rw [ite_eq_left en,ite_eq_right no,v9_rax]
    exact ⟨rfl,same⟩
  | cur en yes =>
    rw [ite_eq_right (Nat.not_lt.mpr en.1)] at h1
    obtain ⟨s2,h2,p2,b2,v2_rdi,v2_rsi,v2_rdx,v2_rcx,v2_r8,v2_r9⟩ := runScratch ha he read1 h1 v1_rdi v1_rsi v1_rdx v1_rcx v1_r8 v1_r9 v1_rax
    have read2 : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s2.mem.read := by rw [b2,b1];exact read
    rw [ite_eq_right (Nat.not_lt.mpr en.2)] at h2
    obtain ⟨s3,h3,p3,b3,v3_rdi,v3_rdx,v3_rcx,v3_r8,v3_r9,v3_rax⟩ := runEpoch ha he read2 h2 v2_rdi v2_rsi v2_rdx v2_rcx v2_r8 v2_r9
    have read3 : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s3.mem.read := by rw [b3,b2,b1];exact read
    rw [ite_eq_left yes] at h3
    obtain ⟨s4,h4,p4,b4,v4_rdi,v4_rdx,v4_rcx,v4_r8,v4_r9,v4_rsi⟩ := runCur ha he read3 h3 v3_rdi v3_rdx v3_rcx v3_r8 v3_r9
    have read4 : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s4.mem.read := by rw [b4,b3,b2,b1];exact read
    have yesEpoch : recent a := Or.inr yes
    have val : s4.regs.get .rsi = addr (selected a) := by rw [v4_rsi,selected,ite_eq_left yes]
    obtain ⟨s7,h7,p7,b7,v7_rdi,v7_rsi,v7_rdx,v7_rcx,v7_r8,v7_r9⟩ := runInit ha he read4 en.1 h4 v4_rdi v4_rdx v4_rcx v4_r8 v4_r9 val
    obtain ⟨s8,h8,p8,b8,v8_rdi,v8_rsi,v8_rdx,v8_rcx,v8_r8,v8_r9,v8_r10,v8_r11⟩ := runBeginScan ha he h7 v7_rdi v7_rsi v7_rdx v7_rcx v7_r8 v7_r9
    have fr := read4.step (outSpan he en.1 (off:=8) (by decide)) b7
    rw [← b8] at fr
    obtain ⟨s9,h9,p9,b9,v9_rax⟩ := traverseAll ha he en.1 (idx:=0) (j:=0) fr (Nat.zero_add _) (Nat.le_refl _) h8 v8_rdi v8_rsi v8_rdx v8_rcx v8_r8 v8_r9 v8_r10 v8_r11
    have frame := Filled.frame en.1 b9 (by rw [Nat.zero_add];exact indicesBound) fr
    rw [b8] at b9
    rw [b4,b3,b2,b1,orig] at b7
    refine ⟨s9,h9,p1.join (p2.join (p3.join (p4.join (p7.join (p8.join (p9)))))),frame,⟨?_,fun _ hs => Lantern.Reference.GetUnslashedParticipatingIndices.agreement he hs⟩⟩
    rw [ite_eq_left en,ite_eq_left yesEpoch,v9_rax]
    exact ⟨rfl,filled he en.1 b7 b9⟩
  | prev en ne nz old =>
    rw [ite_eq_right (Nat.not_lt.mpr en.1)] at h1
    obtain ⟨s2,h2,p2,b2,v2_rdi,v2_rsi,v2_rdx,v2_rcx,v2_r8,v2_r9⟩ := runScratch ha he read1 h1 v1_rdi v1_rsi v1_rdx v1_rcx v1_r8 v1_r9 v1_rax
    have read2 : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s2.mem.read := by rw [b2,b1];exact read
    rw [ite_eq_right (Nat.not_lt.mpr en.2)] at h2
    obtain ⟨s3,h3,p3,b3,v3_rdi,v3_rdx,v3_rcx,v3_r8,v3_r9,v3_rax⟩ := runEpoch ha he read2 h2 v2_rdi v2_rsi v2_rdx v2_rcx v2_r8 v2_r9
    have read3 : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s3.mem.read := by rw [b3,b2,b1];exact read
    rw [ite_eq_right ne] at h3
    obtain ⟨s4,h4,p4,b4,v4_rdi,v4_rdx,v4_rcx,v4_r8,v4_r9,v4_rax⟩ := runZero ha he h3 v3_rdi v3_rdx v3_rcx v3_r8 v3_r9 v3_rax
    have read4 : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s4.mem.read := by rw [b4,b3,b2,b1];exact read
    rw [ite_eq_right nz] at h4
    obtain ⟨s5,h5,p5,b5,v5_rdi,v5_rdx,v5_rcx,v5_r8,v5_r9⟩ := runPrevious ha he nz h4 v4_rdi v4_rdx v4_rcx v4_r8 v4_r9 v4_rax
    have read5 : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s5.mem.read := by rw [b5,b4,b3,b2,b1];exact read
    rw [ite_eq_right (not_not_intro old)] at h5
    obtain ⟨s6,h6,p6,b6,v6_rdi,v6_rdx,v6_rcx,v6_r8,v6_r9,v6_rsi⟩ := runPrev ha he read5 h5 v5_rdi v5_rdx v5_rcx v5_r8 v5_r9
    have read6 : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s6.mem.read := by rw [b6,b5,b4,b3,b2,b1];exact read
    have yesEpoch : recent a := Or.inl old
    have val : s6.regs.get .rsi = addr (selected a) := by rw [v6_rsi,selected,ite_eq_right ne]
    obtain ⟨s7,h7,p7,b7,v7_rdi,v7_rsi,v7_rdx,v7_rcx,v7_r8,v7_r9⟩ := runInit ha he read6 en.1 h6 v6_rdi v6_rdx v6_rcx v6_r8 v6_r9 val
    obtain ⟨s8,h8,p8,b8,v8_rdi,v8_rsi,v8_rdx,v8_rcx,v8_r8,v8_r9,v8_r10,v8_r11⟩ := runBeginScan ha he h7 v7_rdi v7_rsi v7_rdx v7_rcx v7_r8 v7_r9
    have fr := read6.step (outSpan he en.1 (off:=8) (by decide)) b7
    rw [← b8] at fr
    obtain ⟨s9,h9,p9,b9,v9_rax⟩ := traverseAll ha he en.1 (idx:=0) (j:=0) fr (Nat.zero_add _) (Nat.le_refl _) h8 v8_rdi v8_rsi v8_rdx v8_rcx v8_r8 v8_r9 v8_r10 v8_r11
    have frame := Filled.frame en.1 b9 (by rw [Nat.zero_add];exact indicesBound) fr
    rw [b8] at b9
    rw [b6,b5,b4,b3,b2,b1,orig] at b7
    refine ⟨s9,h9,p1.join (p2.join (p3.join (p4.join (p5.join (p6.join (p7.join (p8.join (p9)))))))),frame,⟨?_,fun _ hs => Lantern.Reference.GetUnslashedParticipatingIndices.agreement he hs⟩⟩
    rw [ite_eq_left en,ite_eq_left yesEpoch,v9_rax]
    exact ⟨rfl,filled he en.1 b7 b9⟩

end Lantern.Proofs.X86_64.GetUnslashedParticipatingIndices
