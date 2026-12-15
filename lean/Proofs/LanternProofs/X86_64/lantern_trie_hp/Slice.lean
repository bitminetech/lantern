import LanternProofs.X86_64.lantern_trie_hp.Steps

namespace Lantern.Proofs.X86_64.lantern_trie_hp

open X86 Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.TrieHp Lantern.Models
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision (Word)

set_option maxRecDepth 4096
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

open Lantern.Proofs.TrieHp

def sliceTrace : List Nat := [0, 3, 7, 11, 15, 18, 22, 25, 28, 31, 35, 40, 43, 46]

def stemAccess (_ : Memory) (a : Args) : List DataAccess := [⟨false,addr (a.view+0),8⟩,⟨false,addr (a.view+8),8⟩,⟨false,addr (a.view+16),8⟩,⟨false,addr (a.view+24),8⟩]

theorem doSlice {e : Env} {m : Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a)  :
    ∃ t, At e t 49 ∧
      get t .rax = addr (TrieHp.size m a) ∧
      get t .r9 = addr (flag m a) ∧
      get t .rdx = addr (value m a) ∧
      Fragment a.preset e e.cpu t sliceTrace (stemAccess m a) := by
  let s0 := e.cpu
  have p0 : At e e.cpu 0 := ⟨Frame.initial e.cpu ha.2.live, by simpa only [ha.1.offset] using ha.2.pc⟩
  let s3 := next (put s0 .r8 (addr (u64At m (a.view+0)))) 3
  have p3 : At e s3 3 := (p0.write (d := .r8) (by simp [kept,sysvCalleeSaved]) _).next 3
  have ptr0 : get s0 .rdi = addr a.view :=
    (p0.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList,RlpHeader.argsList]))
  have w0 := single (i := load .r8 (addr 0) 3) ha p0 rfl (by decide)
    (show step (load .r8 (addr 0) 3) s0 = s3 from by
      rw [loadStep _ _ _ _ p0.frame.live, viewWord ha p0.frame ptr0 0 (fitWord he.viewFits (by decide))])
    (show accessOf (load .r8 (addr 0) 3) s0 = [⟨false,addr (a.view+0),8⟩] from by
      rw [viewRead,ptr0,← show addr (a.view+0) = addr a.view + addr 0 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s7 := next (put s3 .rcx (addr (u64At m (a.view+8)))) 4
  have p7 : At e s7 7 := (p3.write (d := .rcx) (by simp [kept,sysvCalleeSaved]) _).next 4
  have ptr3 : get s3 .rdi = addr a.view :=
    (p3.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList,RlpHeader.argsList]))
  have w3 := single (i := load .rcx (addr 8) 4) ha p3 rfl (by decide)
    (show step (load .rcx (addr 8) 4) s3 = s7 from by
      rw [loadStep _ _ _ _ p3.frame.live, viewWord ha p3.frame ptr3 8 (fitWord he.viewFits (by decide))])
    (show accessOf (load .rcx (addr 8) 4) s3 = [⟨false,addr (a.view+8),8⟩] from by
      rw [viewRead,ptr3,← show addr (a.view+8) = addr a.view + addr 8 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s11 := next (put s7 .rax (addr (u64At m (a.view+16)))) 4
  have p11 : At e s11 11 := (p7.write (d := .rax) (by simp [kept,sysvCalleeSaved]) _).next 4
  have ptr7 : get s7 .rdi = addr a.view :=
    (p7.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList,RlpHeader.argsList]))
  have w7 := single (i := load .rax (addr 16) 4) ha p7 rfl (by decide)
    (show step (load .rax (addr 16) 4) s7 = s11 from by
      rw [loadStep _ _ _ _ p7.frame.live, viewWord ha p7.frame ptr7 16 (fitWord he.viewFits (by decide))])
    (show accessOf (load .rax (addr 16) 4) s7 = [⟨false,addr (a.view+16),8⟩] from by
      rw [viewRead,ptr7,← show addr (a.view+16) = addr a.view + addr 16 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s15 := next (put s11 .r9 (addr (u64At m (a.view+24)))) 4
  have p15 : At e s15 15 := (p11.write (d := .r9) (by simp [kept,sysvCalleeSaved]) _).next 4
  have ptr11 : get s11 .rdi = addr a.view :=
    (p11.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList,RlpHeader.argsList]))
  have w11 := single (i := load .r9 (addr 24) 4) ha p11 rfl (by decide)
    (show step (load .r9 (addr 24) 4) s11 = s15 from by
      rw [loadStep _ _ _ _ p11.frame.live, viewWord ha p11.frame ptr11 24 (fitWord he.viewFits (by decide))])
    (show accessOf (load .r9 (addr 24) 4) s11 = [⟨false,addr (a.view+24),8⟩] from by
      rw [viewRead,ptr11,← show addr (a.view+24) = addr a.view + addr 24 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s18 := subResult s15 .rax (get s15 .rcx) 3
  have p18 : At e s18 18 := p15.sub (d := .rax) (by simp [kept,sysvCalleeSaved]) _ _
  have w15 := single (acs := []) (i := binReg .sub .rax .rcx) ha p15 rfl (by decide)
    (show step (binReg .sub .rax .rcx) s15 = s18 from subStep _ _ _ p15.frame.live) rfl ⟨rfl,rfl⟩
  let s22 := shifted s18 .shl .rcx 2 (get s18 .rcx <<< 2) 4
  have p22 : At e s22 22 := p18.shiftedAt .shl (r := .rcx) (by simp [kept,sysvCalleeSaved]) 2 _ 4
  have w18 := single (acs := []) (i := fixed .shl .rcx 2 4) ha p18 rfl (by decide)
    (show step (fixed .shl .rcx 2 4) s18 = s22 from shlStep _ .rcx 2 2 4 p18.frame.live rfl (by decide)) rfl ⟨rfl,rfl⟩
  let s25 := byCount s22 ((get s22 .rcx).toNat % 64)
  have p25 : At e s25 25 := p22.byCountAt _
  have w22 := single (acs := []) (i := dynamic) ha p22 rfl (by decide)
    (show step (dynamic) s22 = s25 from dynamicStep _ p22.frame.live) rfl ⟨rfl,rfl⟩
  let s28 := shifted s25 .shr .r8 1 (get s25 .r8 >>> 1) 3
  have p28 : At e s28 28 := p25.shiftedAt .shr (r := .r8) (by simp [kept,sysvCalleeSaved]) 1 _ 3
  have w25 := single (acs := []) (i := fixed .shr .r8 1 3) ha p25 rfl (by decide)
    (show step (fixed .shr .r8 1 3) s25 = s28 from shrStep _ .r8 1 1 3 p25.frame.live rfl (by decide)) rfl ⟨rfl,rfl⟩
  let s31 := next (put s28 .rdx (get s28 .rax)) 3
  have p31 : At e s31 31 := (p28.write (d := .rdx) (by simp [kept,sysvCalleeSaved]) _).next 3
  have w28 := single (acs := []) (i := copyReg .rdx .rax) ha p28 rfl (by decide)
    (show step (copyReg .rdx .rax) s28 = s31 from movStep _ _ _ p28.frame.live) rfl ⟨rfl,rfl⟩
  let s35 := shifted s31 .shl .rdx 2 (get s31 .rdx <<< 2) 4
  have p35 : At e s35 35 := p31.shiftedAt .shl (r := .rdx) (by simp [kept,sysvCalleeSaved]) 2 _ 4
  have w31 := single (acs := []) (i := fixed .shl .rdx 2 4) ha p31 rfl (by decide)
    (show step (fixed .shl .rdx 2 4) s31 = s35 from shlStep _ .rdx 2 2 4 p31.frame.live rfl (by decide)) rfl ⟨rfl,rfl⟩
  let s40 := next (put s35 .rcx (63)) 5
  have p40 : At e s40 40 := (p35.write (d := .rcx) (by simp [kept,sysvCalleeSaved]) _).next 5
  have w35 := single (acs := []) (i := literal .rcx 63 5) ha p35 rfl (by decide)
    (show step (literal .rcx 63 5) s35 = s40 from literalStep _ _ _ _ p35.frame.live) rfl ⟨rfl,rfl⟩
  let s43 := subResult s40 .rcx (get s40 .rdx) 3
  have p43 : At e s43 43 := p40.sub (d := .rcx) (by simp [kept,sysvCalleeSaved]) _ _
  have w40 := single (acs := []) (i := binReg .sub .rcx .rdx) ha p40 rfl (by decide)
    (show step (binReg .sub .rcx .rdx) s40 = s43 from subStep _ _ _ p40.frame.live) rfl ⟨rfl,rfl⟩
  let s46 := byCountR s43 ((get s43 .rcx).toNat % 64)
  have p46 : At e s46 46 := p43.byCountRAt _
  have w43 := single (acs := []) (i := dynamicR) ha p43 rfl (by decide)
    (show step (dynamicR) s43 = s46 from dynamicRStep _ p43.frame.live) rfl ⟨rfl,rfl⟩
  let s49 := next (put s46 .rdx (get s46 .r8)) 3
  have p49 : At e s49 49 := (p46.write (d := .rdx) (by simp [kept,sysvCalleeSaved]) _).next 3
  have w46 := single (acs := []) (i := copyReg .rdx .r8) ha p46 rfl (by decide)
    (show step (copyReg .rdx .r8) s46 = s49 from movStep _ _ _ p46.frame.live) rfl ⟨rfl,rfl⟩
  have all := (((((((((((((w0.append w3).append w7).append w11).append w15).append w18).append w22).append w25).append w28).append w31).append w35).append w40).append w43).append w46)
  refine ⟨s49,p49,?_,?_,?_,all⟩
  · rw [← sizeEq he]
    simp (config := {decide := true}) only [readPutSame,readPutOther,readNext,readAdd,readSub,readShifted,readCountR,readMask,readCount,s3,s7,s11,s15,s18,s22,s25,s28,s31,s35,s40,s43,s46,s49] <;> rfl
  · skip
    simp (config := {decide := true}) only [readPutSame,readPutOther,readNext,readAdd,readSub,readShifted,readCountR,readMask,readCount,s3,s7,s11,s15,s18,s22,s25,s28,s31,s35,s40,s43,s46,s49] <;> rfl
  · rw [← fieldEq he,← sizeEq he]
    simp (config := {decide := true}) only [readPutSame,readPutOther,readNext,readAdd,readSub,readShifted,readCountR,readMask,readCount,s3,s7,s11,s15,s18,s22,s25,s28,s31,s35,s40,s43,s46,s49] <;> rfl

end Lantern.Proofs.X86_64.lantern_trie_hp
