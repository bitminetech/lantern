import LanternProofs.X86_64.lantern_payload_vote.Read6

namespace Lantern.Proofs.X86_64.lantern_payload_vote

open X86 Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.PayloadVote Lantern.Models
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision (Word)

set_option maxRecDepth 4096
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

open Lantern.Proofs.PayloadVote

set_option maxHeartbeats 5000000

def group6Trace : List Nat := [627, 630, 633, 636, 639, 642, 645, 648, 652, 656, 659, 662]

def group6Access (a : Args) : List DataAccess := [⟨false,addr (a.view+0),8⟩, ⟨false,addr (a.view+8),8⟩]

theorem doGroup6 {e : Env} {m : Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) {s627 : Cpu}
    (p627 : At e s627 627)
    (hb : get s627 .rdx = matching m a 6)
    (hi : get s627 .rax = accumulate m a 6) :
    ∃ t, At e t 665 ∧
      get t .rdx = nibbles (matching m a 6) ∧
      get t .rax = accumulate m a 6 ∧
      Fragment a.preset e s627 t group6Trace (group6Access a) := by
  let s630 := next (put s627 .rcx (get s627 .rdx)) 3
  have p630 : At e s630 630 := (p627.write (d := .rcx) (by simp [kept,sysvCalleeSaved]) _).next 3
  have w627 := single (acs := []) (i := copyReg .rcx .rdx) ha p627 rfl (by decide)
    (show step (copyReg .rcx .rdx) s627 = s630 from movStep _ _ _ p627.frame.live) rfl ⟨rfl,rfl⟩
  let s633 := shifted s630 .shr .rcx 1 (get s630 .rcx >>> 1) 3
  have p633 : At e s633 633 := p630.shiftedAt .shr (r := .rcx) (by simp [kept,sysvCalleeSaved]) 1 _ 3
  have w630 := single (acs := []) (i := fixed .shr .rcx 1 3) ha p630 rfl (by decide)
    (show step (fixed .shr .rcx 1 3) s630 = s633 from shrStep _ .rcx 1 1 3 p630.frame.live rfl (by decide)) rfl ⟨rfl,rfl⟩
  let s636 := next (put s633 .r10 (addr (u64At m (a.view+0)))) 3
  have p636 : At e s636 636 := (p633.write (d := .r10) (by simp [kept,sysvCalleeSaved]) _).next 3
  have ptr633 : get s633 .rdi = addr a.view :=
    (p633.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList,RlpHeader.argsList]))
  have w633 := single (i := load .r10 (addr 0) 3) ha p633 rfl (by decide)
    (show step (load .r10 (addr 0) 3) s633 = s636 from by
      rw [loadStep _ _ _ _ p633.frame.live, viewWord ha p633.frame ptr633 0 (fitWord he.viewFits (by decide))])
    (show accessOf (load .r10 (addr 0) 3) s633 = [⟨false,addr (a.view+0),8⟩] from by
      rw [viewRead,ptr633,← show addr (a.view+0) = addr a.view + addr 0 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s639 := maskResult s636
  have p639 : At e s639 639 := p636.mask
  have w636 := single (acs := []) (i := binReg .and .rcx .r10) ha p636 rfl (by decide)
    (show step (binReg .and .rcx .r10) s636 = s639 from maskStep _ p636.frame.live) rfl ⟨rfl,rfl⟩
  let s642 := retainResult s639
  have p642 : At e s642 642 := p639.retain
  have w639 := single (acs := []) (i := binReg .and .rdx .r10) ha p639 rfl (by decide)
    (show step (binReg .and .rdx .r10) s639 = s642 from retainStep _ p639.frame.live) rfl ⟨rfl,rfl⟩
  let s645 := addResult s642 .rdx (get s642 .rcx) 3
  have p645 : At e s645 645 := p642.add (d := .rdx) (by simp [kept,sysvCalleeSaved]) _ _
  have w642 := single (acs := []) (i := binReg .add .rdx .rcx) ha p642 rfl (by decide)
    (show step (binReg .add .rdx .rcx) s642 = s645 from addStep _ _ _ p642.frame.live) rfl ⟨rfl,rfl⟩
  let s648 := next (put s645 .rcx (get s645 .rdx)) 3
  have p648 : At e s648 648 := (p645.write (d := .rcx) (by simp [kept,sysvCalleeSaved]) _).next 3
  have w645 := single (acs := []) (i := copyReg .rcx .rdx) ha p645 rfl (by decide)
    (show step (copyReg .rcx .rdx) s645 = s648 from movStep _ _ _ p645.frame.live) rfl ⟨rfl,rfl⟩
  let s652 := shifted s648 .shr .rcx 2 (get s648 .rcx >>> 2) 4
  have p652 : At e s652 652 := p648.shiftedAt .shr (r := .rcx) (by simp [kept,sysvCalleeSaved]) 2 _ 4
  have w648 := single (acs := []) (i := fixed .shr .rcx 2 4) ha p648 rfl (by decide)
    (show step (fixed .shr .rcx 2 4) s648 = s652 from shrStep _ .rcx 2 2 4 p648.frame.live rfl (by decide)) rfl ⟨rfl,rfl⟩
  let s656 := next (put s652 .r10 (addr (u64At m (a.view+8)))) 4
  have p656 : At e s656 656 := (p652.write (d := .r10) (by simp [kept,sysvCalleeSaved]) _).next 4
  have ptr652 : get s652 .rdi = addr a.view :=
    (p652.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList,RlpHeader.argsList]))
  have w652 := single (i := load .r10 (addr 8) 4) ha p652 rfl (by decide)
    (show step (load .r10 (addr 8) 4) s652 = s656 from by
      rw [loadStep _ _ _ _ p652.frame.live, viewWord ha p652.frame ptr652 8 (fitWord he.viewFits (by decide))])
    (show accessOf (load .r10 (addr 8) 4) s652 = [⟨false,addr (a.view+8),8⟩] from by
      rw [viewRead,ptr652,← show addr (a.view+8) = addr a.view + addr 8 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s659 := maskResult s656
  have p659 : At e s659 659 := p656.mask
  have w656 := single (acs := []) (i := binReg .and .rcx .r10) ha p656 rfl (by decide)
    (show step (binReg .and .rcx .r10) s656 = s659 from maskStep _ p656.frame.live) rfl ⟨rfl,rfl⟩
  let s662 := retainResult s659
  have p662 : At e s662 662 := p659.retain
  have w659 := single (acs := []) (i := binReg .and .rdx .r10) ha p659 rfl (by decide)
    (show step (binReg .and .rdx .r10) s659 = s662 from retainStep _ p659.frame.live) rfl ⟨rfl,rfl⟩
  let s665 := addResult s662 .rdx (get s662 .rcx) 3
  have p665 : At e s665 665 := p662.add (d := .rdx) (by simp [kept,sysvCalleeSaved]) _ _
  have w662 := single (acs := []) (i := binReg .add .rdx .rcx) ha p662 rfl (by decide)
    (show step (binReg .add .rdx .rcx) s662 = s665 from addStep _ _ _ p662.frame.live) rfl ⟨rfl,rfl⟩
  have all := (((((((((((w627.append w630).append w633).append w636).append w639).append w642).append w645).append w648).append w652).append w656).append w659).append w662)
  refine ⟨s665,p665,?_,?_,all⟩
  · skip
    have m1 := he.mask1
    rw [field,SeenSize.ethRead_eq] at m1
    have m2 := he.mask2
    rw [field,SeenSize.ethRead_eq] at m2
    simp (config := {decide := true}) only [readPutSame,readPutOther,readNext,readAdd,readSub,readShifted,readFlip,readMask,readMeet,readRetain,s630,s633,s636,s639,s642,s645,s648,s652,s656,s659,s662,s665,hb,hi,Lantern.Reference.PayloadVote.word,field,SeenSize.ethRead_eq,u64At,nibbles,pairs,merge,mask1,mask2,m1,m2] <;> rfl
  · skip
    have m1 := he.mask1
    rw [field,SeenSize.ethRead_eq] at m1
    have m2 := he.mask2
    rw [field,SeenSize.ethRead_eq] at m2
    simp (config := {decide := true}) only [readPutSame,readPutOther,readNext,readAdd,readSub,readShifted,readFlip,readMask,readMeet,readRetain,s630,s633,s636,s639,s642,s645,s648,s652,s656,s659,s662,s665,hb,hi,Lantern.Reference.PayloadVote.word,field,SeenSize.ethRead_eq,u64At,nibbles,pairs,merge,mask1,mask2,m1,m2] <;> rfl

end Lantern.Proofs.X86_64.lantern_payload_vote
