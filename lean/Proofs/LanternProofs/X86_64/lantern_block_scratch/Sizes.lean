import LanternProofs.X86_64.lantern_block_scratch.Steps

namespace Lantern.Proofs.X86_64.lantern_block_scratch

open X86 Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.BlockScratch Lantern.Models
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision (Word)

set_option maxRecDepth 4096
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

open Lantern.Proofs.BlockScratch

set_option maxHeartbeats 4000000

def sizesTrace : List Nat := [0, 3, 7, 10, 14, 17, 20, 24, 27, 31]

def sizesAccess (a : Args) : List DataAccess := [⟨false,addr (a.view+0),8⟩, ⟨false,addr (a.view+8),8⟩, ⟨false,addr (a.view+16),8⟩]

theorem doSizes {e : Env} {m : Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a)  :
    ∃ t, At e t 34 ∧
      get t .rax = ((((addr (field m a 0) <<< 3) <<< 2) + (addr (field m a 0) <<< 3)) <<< 1) + addr (field m a 8) ∧
      get t .rdx = (addr (field m a 0) <<< 3) + addr (field m a 16) ∧
      Fragment a.preset e e.cpu t sizesTrace (sizesAccess a) := by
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
  let s7 := shifted s3 .shl .rdx 3 (get s3 .rdx <<< 3) 4
  have p7 : At e s7 7 := p3.shiftedAt .shl (r := .rdx) (by simp [kept,sysvCalleeSaved]) 3 _ 4
  have w3 := single (acs := []) (i := fixed .shl .rdx 3 4) ha p3 rfl (by decide)
    (show step (fixed .shl .rdx 3 4) s3 = s7 from shlStep _ .rdx 3 3 4 p3.frame.live rfl (by decide)) rfl ⟨rfl,rfl⟩
  let s10 := next (put s7 .rax (get s7 .rdx)) 3
  have p10 : At e s10 10 := (p7.write (d := .rax) (by simp [kept,sysvCalleeSaved]) _).next 3
  have w7 := single (acs := []) (i := copyReg .rax .rdx) ha p7 rfl (by decide)
    (show step (copyReg .rax .rdx) s7 = s10 from movStep _ _ _ p7.frame.live) rfl ⟨rfl,rfl⟩
  let s14 := shifted s10 .shl .rax 2 (get s10 .rax <<< 2) 4
  have p14 : At e s14 14 := p10.shiftedAt .shl (r := .rax) (by simp [kept,sysvCalleeSaved]) 2 _ 4
  have w10 := single (acs := []) (i := fixed .shl .rax 2 4) ha p10 rfl (by decide)
    (show step (fixed .shl .rax 2 4) s10 = s14 from shlStep _ .rax 2 2 4 p10.frame.live rfl (by decide)) rfl ⟨rfl,rfl⟩
  let s17 := addResult s14 .rax (get s14 .rdx) 3
  have p17 : At e s17 17 := p14.add (d := .rax) (by simp [kept,sysvCalleeSaved]) _ _
  have w14 := single (acs := []) (i := binReg .add .rax .rdx) ha p14 rfl (by decide)
    (show step (binReg .add .rax .rdx) s14 = s17 from addStep _ _ _ p14.frame.live) rfl ⟨rfl,rfl⟩
  let s20 := shifted s17 .shl .rax 1 (get s17 .rax <<< 1) 3
  have p20 : At e s20 20 := p17.shiftedAt .shl (r := .rax) (by simp [kept,sysvCalleeSaved]) 1 _ 3
  have w17 := single (acs := []) (i := fixed .shl .rax 1 3) ha p17 rfl (by decide)
    (show step (fixed .shl .rax 1 3) s17 = s20 from shlStep _ .rax 1 1 3 p17.frame.live rfl (by decide)) rfl ⟨rfl,rfl⟩
  let s24 := next (put s20 .rcx (addr (u64At m (a.view+8)))) 4
  have p24 : At e s24 24 := (p20.write (d := .rcx) (by simp [kept,sysvCalleeSaved]) _).next 4
  have ptr20 : get s20 .rdi = addr a.view :=
    (p20.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList,RlpHeader.argsList]))
  have w20 := single (i := load .rcx (addr 8) 4) ha p20 rfl (by decide)
    (show step (load .rcx (addr 8) 4) s20 = s24 from by
      rw [loadStep _ _ _ _ p20.frame.live, viewWord ha p20.frame ptr20 8 (fitWord he.viewFits (by decide))])
    (show accessOf (load .rcx (addr 8) 4) s20 = [⟨false,addr (a.view+8),8⟩] from by
      rw [viewRead,ptr20,← show addr (a.view+8) = addr a.view + addr 8 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s27 := addResult s24 .rax (get s24 .rcx) 3
  have p27 : At e s27 27 := p24.add (d := .rax) (by simp [kept,sysvCalleeSaved]) _ _
  have w24 := single (acs := []) (i := binReg .add .rax .rcx) ha p24 rfl (by decide)
    (show step (binReg .add .rax .rcx) s24 = s27 from addStep _ _ _ p24.frame.live) rfl ⟨rfl,rfl⟩
  let s31 := next (put s27 .rcx (addr (u64At m (a.view+16)))) 4
  have p31 : At e s31 31 := (p27.write (d := .rcx) (by simp [kept,sysvCalleeSaved]) _).next 4
  have ptr27 : get s27 .rdi = addr a.view :=
    (p27.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList,RlpHeader.argsList]))
  have w27 := single (i := load .rcx (addr 16) 4) ha p27 rfl (by decide)
    (show step (load .rcx (addr 16) 4) s27 = s31 from by
      rw [loadStep _ _ _ _ p27.frame.live, viewWord ha p27.frame ptr27 16 (fitWord he.viewFits (by decide))])
    (show accessOf (load .rcx (addr 16) 4) s27 = [⟨false,addr (a.view+16),8⟩] from by
      rw [viewRead,ptr27,← show addr (a.view+16) = addr a.view + addr 16 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s34 := addResult s31 .rdx (get s31 .rcx) 3
  have p34 : At e s34 34 := p31.add (d := .rdx) (by simp [kept,sysvCalleeSaved]) _ _
  have w31 := single (acs := []) (i := binReg .add .rdx .rcx) ha p31 rfl (by decide)
    (show step (binReg .add .rdx .rcx) s31 = s34 from addStep _ _ _ p31.frame.live) rfl ⟨rfl,rfl⟩
  have all := (((((((((w0.append w3).append w7).append w10).append w14).append w17).append w20).append w24).append w27).append w31)
  refine ⟨s34,p34,?_,?_,all⟩
  · skip
    simp (config := {decide := true}) only [readPutSame,readPutOther,readNext,readAdd,readSub,readShifted,readUnite,readMask,readMeet,readRetain,s3,s7,s10,s14,s17,s20,s24,s27,s31,s34,field,SeenSize.ethRead_eq] <;> rfl
  · skip
    simp (config := {decide := true}) only [readPutSame,readPutOther,readNext,readAdd,readSub,readShifted,readUnite,readMask,readMeet,readRetain,s3,s7,s10,s14,s17,s20,s24,s27,s31,s34,field,SeenSize.ethRead_eq] <;> rfl

end Lantern.Proofs.X86_64.lantern_block_scratch
