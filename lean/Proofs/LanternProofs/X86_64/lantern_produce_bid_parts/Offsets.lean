import LanternProofs.X86_64.lantern_produce_bid_parts.Steps

namespace Lantern.Proofs.X86_64.lantern_produce_bid_parts

open X86 Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.ProduceBidParts Lantern.Models
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision (Word)

set_option maxRecDepth 4096
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

open Lantern.Proofs.ProduceBidParts

set_option maxHeartbeats 4000000

def offsetsTrace : List Nat := [0, 3, 7, 11, 15, 19, 22, 25, 28, 31, 34, 37, 40]

def offsetsAccess (a : Args) : List DataAccess := [⟨false,addr (a.view+0),8⟩, ⟨false,addr (a.view+8),8⟩, ⟨false,addr (a.view+16),8⟩, ⟨false,addr (a.view+24),8⟩, ⟨false,addr (a.view+32),8⟩]

theorem doOffsets {e : Env} {m : Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a)  :
    ∃ t, At e t 43 ∧
      get t .rdx = addr (word0 m a) ∧
      get t .r9 = addr (word1 m a) ∧
      get t .r10 = addr (word2 m a) ∧
      get t .r8 = addr (word3 m a) ∧
      get t .r11 = addr (word4 m a) ∧
      get t .rcx = addr (word5 m a) ∧
      get t .rax = addr (word6 m a) ∧
      Fragment a.preset e e.cpu t offsetsTrace (offsetsAccess a) := by
  let s0 := e.cpu
  have p0 : At e e.cpu 0 := ⟨Frame.initial e.cpu ha.2.live, by simpa only [ha.1.offset] using ha.2.pc⟩
  let s3 := next (put s0 .rdx (addr (u64At m (a.view+0)))) 3
  have p3 : At e s3 3 := (p0.write (d := .rdx) (by simp [kept,sysvCalleeSaved]) _).next 3
  have ptr0 : get s0 .rdi = addr a.view :=
    (p0.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList,RlpHeader.argsList]))
  have w0 := single (i := load .rdx (addr 0) 3) ha p0 rfl (by decide)
    (show step (load .rdx (addr 0) 3) s0 = s3 from by
      rw [loadStep _ _ _ _ p0.frame.live, viewWord ha p0.frame ptr0 0 (fitWord he.viewFits (by decide))])
    (show accessOf (load .rdx (addr 0) 3) s0 = [⟨false,addr (a.view+0),8⟩] from by
      rw [viewRead,ptr0,← show addr (a.view+0) = addr a.view + addr 0 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s7 := next (put s3 .r9 (addr (u64At m (a.view+8)))) 4
  have p7 : At e s7 7 := (p3.write (d := .r9) (by simp [kept,sysvCalleeSaved]) _).next 4
  have ptr3 : get s3 .rdi = addr a.view :=
    (p3.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList,RlpHeader.argsList]))
  have w3 := single (i := load .r9 (addr 8) 4) ha p3 rfl (by decide)
    (show step (load .r9 (addr 8) 4) s3 = s7 from by
      rw [loadStep _ _ _ _ p3.frame.live, viewWord ha p3.frame ptr3 8 (fitWord he.viewFits (by decide))])
    (show accessOf (load .r9 (addr 8) 4) s3 = [⟨false,addr (a.view+8),8⟩] from by
      rw [viewRead,ptr3,← show addr (a.view+8) = addr a.view + addr 8 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s11 := next (put s7 .r8 (addr (u64At m (a.view+16)))) 4
  have p11 : At e s11 11 := (p7.write (d := .r8) (by simp [kept,sysvCalleeSaved]) _).next 4
  have ptr7 : get s7 .rdi = addr a.view :=
    (p7.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList,RlpHeader.argsList]))
  have w7 := single (i := load .r8 (addr 16) 4) ha p7 rfl (by decide)
    (show step (load .r8 (addr 16) 4) s7 = s11 from by
      rw [loadStep _ _ _ _ p7.frame.live, viewWord ha p7.frame ptr7 16 (fitWord he.viewFits (by decide))])
    (show accessOf (load .r8 (addr 16) 4) s7 = [⟨false,addr (a.view+16),8⟩] from by
      rw [viewRead,ptr7,← show addr (a.view+16) = addr a.view + addr 16 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s15 := next (put s11 .rcx (addr (u64At m (a.view+24)))) 4
  have p15 : At e s15 15 := (p11.write (d := .rcx) (by simp [kept,sysvCalleeSaved]) _).next 4
  have ptr11 : get s11 .rdi = addr a.view :=
    (p11.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList,RlpHeader.argsList]))
  have w11 := single (i := load .rcx (addr 24) 4) ha p11 rfl (by decide)
    (show step (load .rcx (addr 24) 4) s11 = s15 from by
      rw [loadStep _ _ _ _ p11.frame.live, viewWord ha p11.frame ptr11 24 (fitWord he.viewFits (by decide))])
    (show accessOf (load .rcx (addr 24) 4) s11 = [⟨false,addr (a.view+24),8⟩] from by
      rw [viewRead,ptr11,← show addr (a.view+24) = addr a.view + addr 24 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s19 := next (put s15 .rax (addr (u64At m (a.view+32)))) 4
  have p19 : At e s19 19 := (p15.write (d := .rax) (by simp [kept,sysvCalleeSaved]) _).next 4
  have ptr15 : get s15 .rdi = addr a.view :=
    (p15.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList,RlpHeader.argsList]))
  have w15 := single (i := load .rax (addr 32) 4) ha p15 rfl (by decide)
    (show step (load .rax (addr 32) 4) s15 = s19 from by
      rw [loadStep _ _ _ _ p15.frame.live, viewWord ha p15.frame ptr15 32 (fitWord he.viewFits (by decide))])
    (show accessOf (load .rax (addr 32) 4) s15 = [⟨false,addr (a.view+32),8⟩] from by
      rw [viewRead,ptr15,← show addr (a.view+32) = addr a.view + addr 32 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s22 := next (put s19 .r10 (get s19 .r8)) 3
  have p22 : At e s22 22 := (p19.write (d := .r10) (by simp [kept,sysvCalleeSaved]) _).next 3
  have w19 := single (acs := []) (i := copyReg .r10 .r8) ha p19 rfl (by decide)
    (show step (copyReg .r10 .r8) s19 = s22 from movStep _ _ _ p19.frame.live) rfl ⟨rfl,rfl⟩
  let s25 := subResult s22 .r10 (get s22 .r9) 3
  have p25 : At e s25 25 := p22.sub (d := .r10) (by simp [kept,sysvCalleeSaved]) _ _
  have w22 := single (acs := []) (i := binReg .sub .r10 .r9) ha p22 rfl (by decide)
    (show step (binReg .sub .r10 .r9) s22 = s25 from subStep _ _ _ p22.frame.live) rfl ⟨rfl,rfl⟩
  let s28 := next (put s25 .r11 (get s25 .rcx)) 3
  have p28 : At e s28 28 := (p25.write (d := .r11) (by simp [kept,sysvCalleeSaved]) _).next 3
  have w25 := single (acs := []) (i := copyReg .r11 .rcx) ha p25 rfl (by decide)
    (show step (copyReg .r11 .rcx) s25 = s28 from movStep _ _ _ p25.frame.live) rfl ⟨rfl,rfl⟩
  let s31 := subResult s28 .r11 (get s28 .r8) 3
  have p31 : At e s31 31 := p28.sub (d := .r11) (by simp [kept,sysvCalleeSaved]) _ _
  have w28 := single (acs := []) (i := binReg .sub .r11 .r8) ha p28 rfl (by decide)
    (show step (binReg .sub .r11 .r8) s28 = s31 from subStep _ _ _ p28.frame.live) rfl ⟨rfl,rfl⟩
  let s34 := addResult s31 .r9 (get s31 .rdx) 3
  have p34 : At e s34 34 := p31.add (d := .r9) (by simp [kept,sysvCalleeSaved]) _ _
  have w31 := single (acs := []) (i := binReg .add .r9 .rdx) ha p31 rfl (by decide)
    (show step (binReg .add .r9 .rdx) s31 = s34 from addStep _ _ _ p31.frame.live) rfl ⟨rfl,rfl⟩
  let s37 := addResult s34 .r8 (get s34 .rdx) 3
  have p37 : At e s37 37 := p34.add (d := .r8) (by simp [kept,sysvCalleeSaved]) _ _
  have w34 := single (acs := []) (i := binReg .add .r8 .rdx) ha p34 rfl (by decide)
    (show step (binReg .add .r8 .rdx) s34 = s37 from addStep _ _ _ p34.frame.live) rfl ⟨rfl,rfl⟩
  let s40 := addResult s37 .rcx (get s37 .rdx) 3
  have p40 : At e s40 40 := p37.add (d := .rcx) (by simp [kept,sysvCalleeSaved]) _ _
  have w37 := single (acs := []) (i := binReg .add .rcx .rdx) ha p37 rfl (by decide)
    (show step (binReg .add .rcx .rdx) s37 = s40 from addStep _ _ _ p37.frame.live) rfl ⟨rfl,rfl⟩
  let s43 := subResult s40 .rax (get s40 .rcx) 3
  have p43 : At e s43 43 := p40.sub (d := .rax) (by simp [kept,sysvCalleeSaved]) _ _
  have w40 := single (acs := []) (i := binReg .sub .rax .rcx) ha p40 rfl (by decide)
    (show step (binReg .sub .rax .rcx) s40 = s43 from subStep _ _ _ p40.frame.live) rfl ⟨rfl,rfl⟩
  have all := ((((((((((((w0.append w3).append w7).append w11).append w15).append w19).append w22).append w25).append w28).append w31).append w34).append w37).append w40)
  obtain ⟨h2,h4,h6⟩ := differences he
  simp only [msg,hdr,blobs,reqs,total,field,SeenSize.ethRead_eq] at h2 h4 h6
  refine ⟨s43,p43,?_,?_,?_,?_,?_,?_,?_,all⟩
  · simp (config := {decide := true}) only [readPutSame,readPutOther,readNext,readAdd,readSub,readShifted,s3,s7,s11,s15,s19,s22,s25,s28,s31,s34,s37,s40,s43,u64At]
    simp only [word0,msg,hdr,blobs,reqs,total,field,SeenSize.ethRead_eq]
  · simp (config := {decide := true}) only [readPutSame,readPutOther,readNext,readAdd,readSub,readShifted,s3,s7,s11,s15,s19,s22,s25,s28,s31,s34,s37,s40,s43,u64At]
    simp only [word1,msg,hdr,blobs,reqs,total,field,SeenSize.ethRead_eq]
    exact (BitVec.ofNat_add ..).symm
  · simp (config := {decide := true}) only [readPutSame,readPutOther,readNext,readAdd,readSub,readShifted,s3,s7,s11,s15,s19,s22,s25,s28,s31,s34,s37,s40,s43,u64At]
    exact h2
  · simp (config := {decide := true}) only [readPutSame,readPutOther,readNext,readAdd,readSub,readShifted,s3,s7,s11,s15,s19,s22,s25,s28,s31,s34,s37,s40,s43,u64At]
    simp only [word3,msg,hdr,blobs,reqs,total,field,SeenSize.ethRead_eq]
    exact (BitVec.ofNat_add ..).symm
  · simp (config := {decide := true}) only [readPutSame,readPutOther,readNext,readAdd,readSub,readShifted,s3,s7,s11,s15,s19,s22,s25,s28,s31,s34,s37,s40,s43,u64At]
    exact h4
  · simp (config := {decide := true}) only [readPutSame,readPutOther,readNext,readAdd,readSub,readShifted,s3,s7,s11,s15,s19,s22,s25,s28,s31,s34,s37,s40,s43,u64At]
    simp only [word5,msg,hdr,blobs,reqs,total,field,SeenSize.ethRead_eq]
    exact (BitVec.ofNat_add ..).symm
  · simp (config := {decide := true}) only [readPutSame,readPutOther,readNext,readAdd,readSub,readShifted,s3,s7,s11,s15,s19,s22,s25,s28,s31,s34,s37,s40,s43,u64At]
    exact h6

end Lantern.Proofs.X86_64.lantern_produce_bid_parts
