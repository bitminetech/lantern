import LanternProofs.X86_64.lantern_trie_key.Steps

namespace Lantern.Proofs.X86_64.lantern_trie_key

open X86 Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.TrieKey Lantern.Models
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision (Word)

set_option maxRecDepth 4096
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

open Lantern.Proofs.TrieKey

def rotateTrace : List Nat := [0, 3, 7, 10, 14, 17, 20, 23, 27, 31, 34, 40, 43, 46]

def stemAccess (_ : Memory) (a : Args) : List DataAccess := [⟨false,addr (a.view+0),8⟩,⟨false,addr (a.view+8),8⟩]

theorem doRotate {e : Env} {m : Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a)  :
    ∃ t, At e t 49 ∧
      get t .rax = addr (index m a) ∧
      Fragment a.preset e e.cpu t rotateTrace (stemAccess m a) := by
  let s0 := e.cpu
  have p0 : At e e.cpu 0 := ⟨Frame.initial e.cpu ha.2.live, by simpa only [ha.1.offset] using ha.2.pc⟩
  let s3 := next (put s0 .rax (addr (u64At m (a.view+0)))) 3
  have p3 : At e s3 3 := (p0.write (d := .rax) (by simp [kept,sysvCalleeSaved]) _).next 3
  have ptr0 : get s0 .rdi = addr a.view :=
    (p0.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList,RlpHeader.argsList]))
  have w0 := single (i := load .rax (addr 0) 3) ha p0 rfl (by decide)
    (show step (load .rax (addr 0) 3) s0 = s3 from by
      rw [loadStep _ _ _ _ p0.frame.live, viewWord ha p0.frame ptr0 0 (fitWord he.viewFits (by decide))])
    (show accessOf (load .rax (addr 0) 3) s0 = [⟨false,addr (a.view+0),8⟩] from by
      rw [viewRead,ptr0,← show addr (a.view+0) = addr a.view + addr 0 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s7 := next (put s3 .rdx (addr (u64At m (a.view+8)))) 4
  have p7 : At e s7 7 := (p3.write (d := .rdx) (by simp [kept,sysvCalleeSaved]) _).next 4
  have ptr3 : get s3 .rdi = addr a.view :=
    (p3.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList,RlpHeader.argsList]))
  have w3 := single (i := load .rdx (addr 8) 4) ha p3 rfl (by decide)
    (show step (load .rdx (addr 8) 4) s3 = s7 from by
      rw [loadStep _ _ _ _ p3.frame.live, viewWord ha p3.frame ptr3 8 (fitWord he.viewFits (by decide))])
    (show accessOf (load .rdx (addr 8) 4) s3 = [⟨false,addr (a.view+8),8⟩] from by
      rw [viewRead,ptr3,← show addr (a.view+8) = addr a.view + addr 8 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s10 := next (put s7 .r9 (get s7 .rax)) 3
  have p10 : At e s10 10 := (p7.write (d := .r9) (by simp [kept,sysvCalleeSaved]) _).next 3
  have w7 := single (acs := []) (i := copyReg .r9 .rax) ha p7 rfl (by decide)
    (show step (copyReg .r9 .rax) s7 = s10 from movStep _ _ _ p7.frame.live) rfl ⟨rfl,rfl⟩
  let s14 := addResult s10 .r9 (1) 4
  have p14 : At e s14 14 := p10.add (d := .r9) (by simp [kept,sysvCalleeSaved]) _ _
  have w10 := single (acs := []) (i := binImm .add .r9 1) ha p10 rfl (by decide)
    (show step (binImm .add .r9 1) s10 = s14 from addImmStep _ _ _ p10.frame.live) rfl ⟨rfl,rfl⟩
  let s17 := next (put s14 .rcx (get s14 .r9)) 3
  have p17 : At e s17 17 := (p14.write (d := .rcx) (by simp [kept,sysvCalleeSaved]) _).next 3
  have w14 := single (acs := []) (i := copyReg .rcx .r9) ha p14 rfl (by decide)
    (show step (copyReg .rcx .r9) s14 = s17 from movStep _ _ _ p14.frame.live) rfl ⟨rfl,rfl⟩
  let s20 := subResult s17 .r9 (get s17 .rdx) 3
  have p20 : At e s20 20 := p17.sub (d := .r9) (by simp [kept,sysvCalleeSaved]) _ _
  have w17 := single (acs := []) (i := binReg .sub .r9 .rdx) ha p17 rfl (by decide)
    (show step (binReg .sub .r9 .rdx) s17 = s20 from subStep _ _ _ p17.frame.live) rfl ⟨rfl,rfl⟩
  let s23 := subResult s20 .rdx (get s20 .rcx) 3
  have p23 : At e s23 23 := p20.sub (d := .rdx) (by simp [kept,sysvCalleeSaved]) _ _
  have w20 := single (acs := []) (i := binReg .sub .rdx .rcx) ha p20 rfl (by decide)
    (show step (binReg .sub .rdx .rcx) s20 = s23 from subStep _ _ _ p20.frame.live) rfl ⟨rfl,rfl⟩
  let s27 := shifted s23 .shr .r9 63 (get s23 .r9 >>> 63) 4
  have p27 : At e s27 27 := p23.shiftedAt .shr (r := .r9) (by simp [kept,sysvCalleeSaved]) 63 _ 4
  have w23 := single (acs := []) (i := fixed .shr .r9 63) ha p23 rfl (by decide)
    (show step (fixed .shr .r9 63) s23 = s27 from shrStep _ .r9 63 63 p23.frame.live rfl (by decide)) rfl ⟨rfl,rfl⟩
  let s31 := shifted s27 .shr .rdx 63 (get s27 .rdx >>> 63) 4
  have p31 : At e s31 31 := p27.shiftedAt .shr (r := .rdx) (by simp [kept,sysvCalleeSaved]) 63 _ 4
  have w27 := single (acs := []) (i := fixed .shr .rdx 63) ha p27 rfl (by decide)
    (show step (fixed .shr .rdx 63) s27 = s31 from shrStep _ .rdx 63 63 p27.frame.live rfl (by decide)) rfl ⟨rfl,rfl⟩
  let s34 := addResult s31 .rax (get s31 .r9) 3
  have p34 : At e s34 34 := p31.add (d := .rax) (by simp [kept,sysvCalleeSaved]) _ _
  have w31 := single (acs := []) (i := binReg .add .rax .r9) ha p31 rfl (by decide)
    (show step (binReg .add .rax .r9) s31 = s34 from addStep _ _ _ p31.frame.live) rfl ⟨rfl,rfl⟩
  let s40 := next (put s34 .r8 (0)) 6
  have p40 : At e s40 40 := (p34.write (d := .r8) (by simp [kept,sysvCalleeSaved]) _).next 6
  have w34 := single (acs := []) (i := literal .r8 0 6) ha p34 rfl (by decide)
    (show step (literal .r8 0 6) s34 = s40 from literalStep _ _ _ _ p34.frame.live) rfl ⟨rfl,rfl⟩
  let s43 := subResult s40 .r8 (get s40 .r9) 3
  have p43 : At e s43 43 := p40.sub (d := .r8) (by simp [kept,sysvCalleeSaved]) _ _
  have w40 := single (acs := []) (i := binReg .sub .r8 .r9) ha p40 rfl (by decide)
    (show step (binReg .sub .r8 .r9) s40 = s43 from subStep _ _ _ p40.frame.live) rfl ⟨rfl,rfl⟩
  let s46 := subResult s43 .r8 (get s43 .rdx) 3
  have p46 : At e s46 46 := p43.sub (d := .r8) (by simp [kept,sysvCalleeSaved]) _ _
  have w43 := single (acs := []) (i := binReg .sub .r8 .rdx) ha p43 rfl (by decide)
    (show step (binReg .sub .r8 .rdx) s43 = s46 from subStep _ _ _ p43.frame.live) rfl ⟨rfl,rfl⟩
  let s49 := maskResult s46
  have p49 : At e s49 49 := p46.mask
  have w46 := single (acs := []) (i := binReg .and .rax .r8) ha p46 rfl (by decide)
    (show step (binReg .and .rax .r8) s46 = s49 from maskStep _ p46.frame.live) rfl ⟨rfl,rfl⟩
  have all := (((((((((((((w0.append w3).append w7).append w10).append w14).append w17).append w20).append w23).append w27).append w31).append w34).append w40).append w43).append w46)
  refine ⟨s49,p49,?_,all⟩
  · rw [← rotated he]
    simp (config := {decide := true}) only [readPutSame,readPutOther,readNext,readAdd,readSub,readShifted,readUnite,readMask,readCount,s3,s7,s10,s14,s17,s20,s23,s27,s31,s34,s40,s43,s46,s49] <;> rfl

end Lantern.Proofs.X86_64.lantern_trie_key
