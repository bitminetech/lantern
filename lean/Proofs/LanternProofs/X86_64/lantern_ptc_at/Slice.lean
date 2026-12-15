import LanternProofs.X86_64.lantern_ptc_at.Steps

namespace Lantern.Proofs.X86_64.lantern_ptc_at

open X86 Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.PtcAt Lantern.Models
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision (Word)

set_option maxRecDepth 4096
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

open Lantern.Proofs.PtcAt

def sliceTrace : List Nat := [0, 3, 7, 11, 15, 18, 21, 24]

def stemAccess (_ : Memory) (a : Args) : List DataAccess := [⟨false,addr (a.view+0),8⟩,⟨false,addr (a.view+8),8⟩,⟨false,addr (a.view+16),8⟩,⟨false,addr (a.view+24),8⟩]

theorem doSlice {e : Env} {m : Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a)  :
    ∃ t, At e t 27 ∧
      get t .r8 = ((addr (currentSlot m a)) >>> amount (addr (Lantern.Reference.PtcAt.shift m a))) <<< amount (addr (Lantern.Reference.PtcAt.shift m a)) ∧
      get t .r10 = (addr (currentSlot m a)) >>> amount (addr (Lantern.Reference.PtcAt.shift m a)) ∧
      get t .rax = addr (forkEpoch m a) ∧
      get t .rdx = addr (requested m a) ∧
      get t .r9 = addr (requested m a) ∧
      get t .rcx = addr (Lantern.Reference.PtcAt.shift m a) ∧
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
  let s7 := next (put s3 .rdx (addr (u64At m (a.view+8)))) 4
  have p7 : At e s7 7 := (p3.write (d := .rdx) (by simp [kept,sysvCalleeSaved]) _).next 4
  have ptr3 : get s3 .rdi = addr a.view :=
    (p3.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList,RlpHeader.argsList]))
  have w3 := single (i := load .rdx (addr 8) 4) ha p3 rfl (by decide)
    (show step (load .rdx (addr 8) 4) s3 = s7 from by
      rw [loadStep _ _ _ _ p3.frame.live, viewWord ha p3.frame ptr3 8 (fitWord he.viewFits (by decide))])
    (show accessOf (load .rdx (addr 8) 4) s3 = [⟨false,addr (a.view+8),8⟩] from by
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
  let s15 := next (put s11 .rcx (addr (u64At m (a.view+24)))) 4
  have p15 : At e s15 15 := (p11.write (d := .rcx) (by simp [kept,sysvCalleeSaved]) _).next 4
  have ptr11 : get s11 .rdi = addr a.view :=
    (p11.frame.regs .rdi (by simp [kept])).trans (ha.2.argValues 0 (by simp [argsList,RlpHeader.argsList]))
  have w11 := single (i := load .rcx (addr 24) 4) ha p11 rfl (by decide)
    (show step (load .rcx (addr 24) 4) s11 = s15 from by
      rw [loadStep _ _ _ _ p11.frame.live, viewWord ha p11.frame ptr11 24 (fitWord he.viewFits (by decide))])
    (show accessOf (load .rcx (addr 24) 4) s11 = [⟨false,addr (a.view+24),8⟩] from by
      rw [viewRead,ptr11,← show addr (a.view+24) = addr a.view + addr 24 from BitVec.ofNat_add ..]) ⟨rfl,rfl⟩
  let s18 := byCountR s15 ((get s15 .rcx).toNat % 64)
  have p18 : At e s18 18 := p15.byCountRAt _
  have w15 := single (acs := []) (i := dynamicR) ha p15 rfl (by decide)
    (show step (dynamicR) s15 = s18 from dynamicRStep _ p15.frame.live) rfl ⟨rfl,rfl⟩
  let s21 := next (put s18 .r10 (get s18 .r8)) 3
  have p21 : At e s21 21 := (p18.write (d := .r10) (by simp [kept,sysvCalleeSaved]) _).next 3
  have w18 := single (acs := []) (i := copyReg .r10 .r8) ha p18 rfl (by decide)
    (show step (copyReg .r10 .r8) s18 = s21 from movStep _ _ _ p18.frame.live) rfl ⟨rfl,rfl⟩
  let s24 := byCount s21 ((get s21 .rcx).toNat % 64)
  have p24 : At e s24 24 := p21.byCountAt _
  have w21 := single (acs := []) (i := dynamic) ha p21 rfl (by decide)
    (show step (dynamic) s21 = s24 from dynamicStep _ p21.frame.live) rfl ⟨rfl,rfl⟩
  let s27 := next (put s24 .r9 (get s24 .rdx)) 3
  have p27 : At e s27 27 := (p24.write (d := .r9) (by simp [kept,sysvCalleeSaved]) _).next 3
  have w24 := single (acs := []) (i := copyReg .r9 .rdx) ha p24 rfl (by decide)
    (show step (copyReg .r9 .rdx) s24 = s27 from movStep _ _ _ p24.frame.live) rfl ⟨rfl,rfl⟩
  have all := (((((((w0.append w3).append w7).append w11).append w15).append w18).append w21).append w24)
  refine ⟨s27,p27,?_,?_,?_,?_,?_,?_,all⟩
  · skip
    simp (config := {decide := true}) only [readPutSame,readPutOther,readNext,readAdd,readSub,readShifted,readCountR,readMask,readReject,readUnite,readLower,readUpper,readCount,s3,s7,s11,s15,s18,s21,s24,s27] <;> rfl
  · skip
    simp (config := {decide := true}) only [readPutSame,readPutOther,readNext,readAdd,readSub,readShifted,readCountR,readMask,readReject,readUnite,readLower,readUpper,readCount,s3,s7,s11,s15,s18,s21,s24,s27] <;> rfl
  · skip
    simp (config := {decide := true}) only [readPutSame,readPutOther,readNext,readAdd,readSub,readShifted,readCountR,readMask,readReject,readUnite,readLower,readUpper,readCount,s3,s7,s11,s15,s18,s21,s24,s27] <;> rfl
  · skip
    simp (config := {decide := true}) only [readPutSame,readPutOther,readNext,readAdd,readSub,readShifted,readCountR,readMask,readReject,readUnite,readLower,readUpper,readCount,s3,s7,s11,s15,s18,s21,s24,s27] <;> rfl
  · skip
    simp (config := {decide := true}) only [readPutSame,readPutOther,readNext,readAdd,readSub,readShifted,readCountR,readMask,readReject,readUnite,readLower,readUpper,readCount,s3,s7,s11,s15,s18,s21,s24,s27] <;> rfl
  · skip
    simp (config := {decide := true}) only [readPutSame,readPutOther,readNext,readAdd,readSub,readShifted,readCountR,readMask,readReject,readUnite,readLower,readUpper,readCount,s3,s7,s11,s15,s18,s21,s24,s27] <;> rfl

end Lantern.Proofs.X86_64.lantern_ptc_at
