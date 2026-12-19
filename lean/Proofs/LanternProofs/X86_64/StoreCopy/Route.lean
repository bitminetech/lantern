import LanternProofs.StoreResizeSchedule
import LanternProofs.X86_64.StoreCopy.Relocate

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

theorem reject (ha : admitted e m a) (he : Entry m a) (no : ¬sufficient a)
    (orig : s.mem.read = m)
    (h : Ready e a s 250) :
    ∃ t, Ready e a t 255 ∧
      Segment e s t (eventsLog e a ([.bad])) (eventsData e a ([.bad])) ∧
      Unchanged m a t.mem.read ∧
      Result m a (t.regs.get .rax).toNat t.mem.read := by
  obtain ⟨s1,h1,p1,b1,v1_rax⟩ := runBad ha h
  refine ⟨s1,h1,p1,?_,?_⟩
  · rw [b1,orig];exact fun _ _ => rfl
  · rw [b1,orig,v1_rax]
    refine ⟨fitsRoom_iff he,?_⟩
    rw [ite_eq_right no]
    exact ⟨rfl,rfl⟩

theorem route (ha : admitted e m a) (he : Entry m a) {last : EndAt}
    (sched : Schedule 1 a last path)
    (h : Ready e a s 0) (orig : s.mem.read = m)
    (grdi : s.regs.get .rdi = addr (a.store))
    (grsi : s.regs.get .rsi = addr (a.room))
    (grdx : s.regs.get .rdx = addr (a.out)) :
    ∃ t, Ready e a t (returnAt last) ∧
      Segment e s t (eventsLog e a (path)) (eventsData e a (path)) ∧
      Unchanged m a t.mem.read ∧
      Result m a (t.regs.get .rax).toNat t.mem.read := by
  cases sched with
  | blocks stop =>
    have no : ¬sufficient a := by rw [tests he];omega
    obtain ⟨s1,h1,p1,b1,v1_r9,v1_r8,v1_r10,v1_rax⟩ := runBlocks ha he orig h grdi grsi grdx
    rw [ite_eq_left stop] at h1
    have o1 : s1.mem.read = m := by rw [b1,orig]
    obtain ⟨s8,h8,p8,b8,res⟩ := reject ha he no o1 h1
    exact ⟨s8,h8,p1.join (p8),b8,res⟩
  | count b stop =>
    have no : ¬sufficient a := by rw [tests he];omega
    obtain ⟨s1,h1,p1,b1,v1_r9,v1_r8,v1_r10,v1_rax⟩ := runBlocks ha he orig h grdi grsi grdx
    rw [ite_eq_right (by omega)] at h1
    have o1 : s1.mem.read = m := by rw [b1,orig]
    obtain ⟨s2,h2,p2,b2,v2_r9,v2_r8,v2_r10,v2_rax⟩ := runCount ha he o1 h1 v1_r9 v1_r8 v1_r10 v1_rax
    rw [ite_eq_left stop] at h2
    have o2 : s2.mem.read = m := by rw [b2,b1,orig]
    obtain ⟨s8,h8,p8,b8,res⟩ := reject ha he no o2 h2
    exact ⟨s8,h8,p1.join (p2.join (p8)),b8,res⟩
  | mul b c stop =>
    have no : ¬sufficient a := by rw [tests he];omega
    obtain ⟨s1,h1,p1,b1,v1_r9,v1_r8,v1_r10,v1_rax⟩ := runBlocks ha he orig h grdi grsi grdx
    rw [ite_eq_right (by omega)] at h1
    have o1 : s1.mem.read = m := by rw [b1,orig]
    obtain ⟨s2,h2,p2,b2,v2_r9,v2_r8,v2_r10,v2_rax⟩ := runCount ha he o1 h1 v1_r9 v1_r8 v1_r10 v1_rax
    rw [ite_eq_right (by omega)] at h2
    obtain ⟨s3,h3,p3,b3,v3_r9,v3_r8,v3_r10,v3_rax⟩ := runMultiply ha he h2 v2_r9 v2_r8 v2_r10 v2_rax
    rw [ite_eq_left stop] at h3
    have o3 : s3.mem.read = m := by rw [b3,b2,b1,orig]
    obtain ⟨s8,h8,p8,b8,res⟩ := reject ha he no o3 h3
    exact ⟨s8,h8,p1.join (p2.join (p3.join (p8))),b8,res⟩
  | add b c j stop =>
    have no : ¬sufficient a := by rw [tests he];unfold offsetOf at *;omega
    obtain ⟨s1,h1,p1,b1,v1_r9,v1_r8,v1_r10,v1_rax⟩ := runBlocks ha he orig h grdi grsi grdx
    rw [ite_eq_right (by omega)] at h1
    have o1 : s1.mem.read = m := by rw [b1,orig]
    obtain ⟨s2,h2,p2,b2,v2_r9,v2_r8,v2_r10,v2_rax⟩ := runCount ha he o1 h1 v1_r9 v1_r8 v1_r10 v1_rax
    rw [ite_eq_right (by omega)] at h2
    obtain ⟨s3,h3,p3,b3,v3_r9,v3_r8,v3_r10,v3_rax⟩ := runMultiply ha he h2 v2_r9 v2_r8 v2_r10 v2_rax
    rw [ite_eq_right (by omega)] at h3
    obtain ⟨s4,h4,p4,b4,v4_r9,v4_r8,v4_r10,v4_rax⟩ := runOffset ha he j h3 v3_r9 v3_r8 v3_r10 v3_rax
    rw [ite_eq_left stop] at h4
    have o4 : s4.mem.read = m := by rw [b4,b3,b2,b1,orig]
    obtain ⟨s8,h8,p8,b8,res⟩ := reject ha he no o4 h4
    exact ⟨s8,h8,p1.join (p2.join (p3.join (p4.join (p8)))),b8,res⟩
  | offset b c j k stop =>
    have no : ¬sufficient a := by rw [tests he];unfold offsetOf at *;omega
    obtain ⟨s1,h1,p1,b1,v1_r9,v1_r8,v1_r10,v1_rax⟩ := runBlocks ha he orig h grdi grsi grdx
    rw [ite_eq_right (by omega)] at h1
    have o1 : s1.mem.read = m := by rw [b1,orig]
    obtain ⟨s2,h2,p2,b2,v2_r9,v2_r8,v2_r10,v2_rax⟩ := runCount ha he o1 h1 v1_r9 v1_r8 v1_r10 v1_rax
    rw [ite_eq_right (by omega)] at h2
    obtain ⟨s3,h3,p3,b3,v3_r9,v3_r8,v3_r10,v3_rax⟩ := runMultiply ha he h2 v2_r9 v2_r8 v2_r10 v2_rax
    rw [ite_eq_right (by omega)] at h3
    obtain ⟨s4,h4,p4,b4,v4_r9,v4_r8,v4_r10,v4_rax⟩ := runOffset ha he j h3 v3_r9 v3_r8 v3_r10 v3_rax
    rw [ite_eq_right (by omega)] at h4
    have o4 : s4.mem.read = m := by rw [b4,b3,b2,b1,orig]
    obtain ⟨s5,h5,p5,b5,v5_r9,v5_r8,v5_r10,v5_r11,v5_rax,v5_rcx⟩ := runHeader ha he o4 k h4 v4_r9 v4_r8 v4_r10 v4_rax
    rw [ite_eq_left stop] at h5
    have o5 : s5.mem.read = m := by rw [b5,b4,b3,b2,b1,orig]
    obtain ⟨s8,h8,p8,b8,res⟩ := reject ha he no o5 h5
    exact ⟨s8,h8,p1.join (p2.join (p3.join (p4.join (p5.join (p8))))),b8,res⟩
  | space b c j k l stop =>
    have no : ¬sufficient a := by rw [tests he];unfold offsetOf at *;omega
    obtain ⟨s1,h1,p1,b1,v1_r9,v1_r8,v1_r10,v1_rax⟩ := runBlocks ha he orig h grdi grsi grdx
    rw [ite_eq_right (by omega)] at h1
    have o1 : s1.mem.read = m := by rw [b1,orig]
    obtain ⟨s2,h2,p2,b2,v2_r9,v2_r8,v2_r10,v2_rax⟩ := runCount ha he o1 h1 v1_r9 v1_r8 v1_r10 v1_rax
    rw [ite_eq_right (by omega)] at h2
    obtain ⟨s3,h3,p3,b3,v3_r9,v3_r8,v3_r10,v3_rax⟩ := runMultiply ha he h2 v2_r9 v2_r8 v2_r10 v2_rax
    rw [ite_eq_right (by omega)] at h3
    obtain ⟨s4,h4,p4,b4,v4_r9,v4_r8,v4_r10,v4_rax⟩ := runOffset ha he j h3 v3_r9 v3_r8 v3_r10 v3_rax
    rw [ite_eq_right (by omega)] at h4
    have o4 : s4.mem.read = m := by rw [b4,b3,b2,b1,orig]
    obtain ⟨s5,h5,p5,b5,v5_r9,v5_r8,v5_r10,v5_r11,v5_rax,v5_rcx⟩ := runHeader ha he o4 k h4 v4_r9 v4_r8 v4_r10 v4_rax
    rw [ite_eq_right (by omega)] at h5
    obtain ⟨s6,h6,p6,b6,v6_r9,v6_r8,v6_r10,v6_r11⟩ := runCapacity ha he l h5 v5_r9 v5_r8 v5_r10 v5_r11 v5_rax v5_rcx
    rw [ite_eq_left stop] at h6
    have o6 : s6.mem.read = m := by rw [b6,b5,b4,b3,b2,b1,orig]
    obtain ⟨s8,h8,p8,b8,res⟩ := reject ha he no o6 h6
    exact ⟨s8,h8,p1.join (p2.join (p3.join (p4.join (p5.join (p6.join (p8)))))),b8,res⟩
  | ok en =>
    obtain ⟨b,c,j,k,l,z⟩ := (tests he).mp en
    change offsetOf a < 2^64 at k
    change offsetOf a ≤ a.capacity at l
    obtain ⟨s1,h1,p1,b1,v1_r9,v1_r8,v1_r10,v1_rax⟩ := runBlocks ha he orig h grdi grsi grdx
    rw [ite_eq_right (by omega)] at h1
    have o1 : s1.mem.read = m := by rw [b1,orig]
    obtain ⟨s2,h2,p2,b2,v2_r9,v2_r8,v2_r10,v2_rax⟩ := runCount ha he o1 h1 v1_r9 v1_r8 v1_r10 v1_rax
    rw [ite_eq_right (by omega)] at h2
    obtain ⟨s3,h3,p3,b3,v3_r9,v3_r8,v3_r10,v3_rax⟩ := runMultiply ha he h2 v2_r9 v2_r8 v2_r10 v2_rax
    rw [ite_eq_right (by omega)] at h3
    obtain ⟨s4,h4,p4,b4,v4_r9,v4_r8,v4_r10,v4_rax⟩ := runOffset ha he j h3 v3_r9 v3_r8 v3_r10 v3_rax
    rw [ite_eq_right (by omega)] at h4
    have o4 : s4.mem.read = m := by rw [b4,b3,b2,b1,orig]
    obtain ⟨s5,h5,p5,b5,v5_r9,v5_r8,v5_r10,v5_r11,v5_rax,v5_rcx⟩ := runHeader ha he o4 k h4 v4_r9 v4_r8 v4_r10 v4_rax
    rw [ite_eq_right (by omega)] at h5
    obtain ⟨s6,h6,p6,b6,v6_r9,v6_r8,v6_r10,v6_r11⟩ := runCapacity ha he l h5 v5_r9 v5_r8 v5_r10 v5_r11 v5_rax v5_rcx
    rw [ite_eq_right (by omega)] at h6
    obtain ⟨s7,h7,p7,b7,v7_r9,v7_r8,v7_r10,v7_r11,v7_rdi,v7_rsi,v7_rcx⟩ := runSetup ha he h6 v6_r9 v6_r8 v6_r10 v6_r11
    have o7 : s7.mem.read = m := by rw [b7,b6,b5,b4,b3,b2,b1,orig]
    obtain ⟨s8,h8,p8,b8,res⟩ := relocate ha he en o7 h7 v7_r9 v7_r8 v7_r10 v7_r11 v7_rdi v7_rsi v7_rcx
    exact ⟨s8,h8,p1.join (p2.join (p3.join (p4.join (p5.join (p6.join (p7.join (p8))))))),b8,res⟩

end Lantern.Proofs.X86_64.StoreCopy
