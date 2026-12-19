import LanternProofs.X86_64.StoreCopy.Copy
import LanternProofs.StoreResizeSchedule
import LanternProofs.X86_64.StoreCopy.Clear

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

theorem relocate (ha : admitted e m a) (he : Entry m a) (en : sufficient a)
    (orig : s.mem.read = m)
    (h : Ready e a s 115)
    (gr9 : s.regs.get .r9 = addr (a.store))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr10 : s.regs.get .r10 = addr (a.validators))
    (gr11 : s.regs.get .r11 = addr (offsetOf a))
    (grdi : s.regs.get .rdi = addr (a.out+8))
    (grsi : s.regs.get .rsi = addr (a.store+8))
    (grcx : s.regs.get .rcx = addr (2216)) :
    ∃ t, Ready e a t 249 ∧
      Segment e s t (eventsLog e a (moved 1 a)) (eventsData e a (moved 1 a)) ∧
      Unchanged m a t.mem.read ∧
      Result m a (t.regs.get .rax).toNat t.mem.read := by
  obtain ⟨s1,h1,p1,b1,r1,t1⟩ := runCopy ha he en .fixed h ⟨grsi,grdi,grcx⟩
  have v1_r9 : s1.regs.get .r9 = addr (a.store) := (r1.zr9).trans gr9
  have v1_r8 : s1.regs.get .r8 = addr (a.out) := (r1.zr8).trans gr8
  have v1_r10 : s1.regs.get .r10 = addr (a.validators) := (r1.zr10).trans gr10
  have v1_r11 : s1.regs.get .r11 = addr (offsetOf a) := (r1.zr11).trans gr11
  have v1_rdi : s1.regs.get .rdi = addr (a.out+2224) := t1.dst
  rw [orig] at b1
  obtain ⟨s2,h2,p2,b2,v2_r9,v2_r8,v2_r10,v2_r11,v2_rdi⟩ := runFixFirst ha he en h1 v1_r9 v1_r8 v1_r10 v1_r11 v1_rdi
  obtain ⟨s3,h3,p3,b3,v3_r9,v3_r8,v3_r10,v3_r11,v3_rdi⟩ := runFixSecond ha he en h2 v2_r9 v2_r8 v2_r10 v2_r11 v2_rdi
  obtain ⟨s4,h4,p4,b4,v4_r9,v4_r8,v4_r10,v4_r11,v4_rdi⟩ := runFixThird ha he en h3 v3_r9 v3_r8 v3_r10 v3_r11 v3_rdi
  obtain ⟨fr,hd⟩ := Lantern.Proofs.StoreCopy.fixed he en b1 b2 b3 b4
  obtain ⟨s5,h5,p5,b5,v5_r9,v5_r8,v5_r10,v5_r11,v5_rdi,v5_rsi,v5_rcx⟩ := runNodeSetup ha he fr h4 v4_r9 v4_r8 v4_r10 v4_r11 v4_rdi
  obtain ⟨s6,h6,p6,b6,r6,t6⟩ := runCopy ha he en .nodes h5 ⟨v5_rsi,v5_rdi,v5_rcx⟩
  have v6_r9 : s6.regs.get .r9 = addr (a.store) := (r6.zr9).trans v5_r9
  have v6_r8 : s6.regs.get .r8 = addr (a.out) := (r6.zr8).trans v5_r8
  have v6_r10 : s6.regs.get .r10 = addr (a.validators) := (r6.zr10).trans v5_r10
  have v6_r11 : s6.regs.get .r11 = addr (offsetOf a) := (r6.zr11).trans v5_r11
  rw [b5] at b6
  have read := ((regions he en).2.1.moved he fr b6).1
  obtain ⟨s7,h7,p7,b7,v7_rsi,v7_rdi,v7_rcx,v7_r10⟩ := runVoteSetup ha he read en h6 v6_r9 v6_r8 v6_r10 v6_r11
  obtain ⟨s8,h8,p8,b8,r8,t8⟩ := runCopy ha he en .votes h7 ⟨v7_rsi,v7_rdi,v7_rcx⟩
  have v8_r10 : s8.regs.get .r10 = addr (a.validators-a.count) := (r8.zr10).trans v7_r10
  have v8_rdi : s8.regs.get .rdi = addr (cell a a.count) := t8.dst
  rw [b7] at b8
  have prg := relocated he en fr hd b6 b8
  obtain ⟨s9,h9,p9,b9⟩ := complete ha he en prg h8 v8_r10 v8_rdi
  obtain ⟨s10,h10,p10,b10,v10_rax⟩ := runGood ha h9
  obtain ⟨frame,ok⟩ := b9.done he en
  refine ⟨s10,h10,?_,by rw [b10];exact frame,by rw [b10,v10_rax];exact ok⟩
  simp only [moved,appLog,appData]
  exact p1.join (p2.join (p3.join (p4.join (p5.join (p6.join (p7.join (p8.join (p9.join (p10)))))))))

end Lantern.Proofs.X86_64.StoreCopy
