import LanternProofs.X86_64.lantern_ptc_at.Slice

namespace Lantern.Proofs.X86_64.lantern_ptc_at

open X86 Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.PtcAt Lantern.Models
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision (Word)

set_option maxRecDepth 4096
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

open Lantern.Proofs.PtcAt

def tagTrace : List Nat := [27, 30, 36, 39, 42, 45]

theorem doTag {e : Env} {m : Memory} {a : Args}
    (ha : admitted e m a) {s27 : Cpu}
    (p27 : At e s27 27)
    (hv : get s27 .r8 = ((addr (currentSlot m a)) >>> amount (addr (Lantern.Reference.PtcAt.shift m a))) <<< amount (addr (Lantern.Reference.PtcAt.shift m a)))
    (hw : get s27 .r10 = (addr (currentSlot m a)) >>> amount (addr (Lantern.Reference.PtcAt.shift m a)))
    (hi : get s27 .rax = addr (forkEpoch m a))
    (hb : get s27 .rdx = addr (requested m a))
    (ht : get s27 .r9 = addr (requested m a))
    (hu : get s27 .rcx = addr (Lantern.Reference.PtcAt.shift m a)) :
    ∃ t, At e t 48 ∧
      get t .rdx = raw (addr (currentSlot m a)) (addr (requested m a)) (addr (Lantern.Reference.PtcAt.shift m a)) ∧
      get t .rax = addr (forkEpoch m a) ∧
      get t .r10 = (addr (currentSlot m a)) >>> amount (addr (Lantern.Reference.PtcAt.shift m a)) ∧
      get t .r8 = (addr (requested m a)) >>> amount (addr (Lantern.Reference.PtcAt.shift m a)) ∧
      Fragment a.preset e s27 t tagTrace [] := by
  let s30 := subResult s27 .rdx (get s27 .r8) 3
  have p30 : At e s30 30 := p27.sub (d := .rdx) (by simp [kept,sysvCalleeSaved]) _ _
  have w27 := single (acs := []) (i := binReg .sub .rdx .r8) ha p27 rfl (by decide)
    (show step (binReg .sub .rdx .r8) s27 = s30 from subStep _ _ _ p27.frame.live) rfl ⟨rfl,rfl⟩
  let s36 := next (put s30 .r8 (1)) 6
  have p36 : At e s36 36 := (p30.write (d := .r8) (by simp [kept,sysvCalleeSaved]) _).next 6
  have w30 := single (acs := []) (i := literal .r8 1 6) ha p30 rfl (by decide)
    (show step (literal .r8 1 6) s30 = s36 from literalStep _ _ _ _ p30.frame.live) rfl ⟨rfl,rfl⟩
  let s39 := byCount s36 ((get s36 .rcx).toNat % 64)
  have p39 : At e s39 39 := p36.byCountAt _
  have w36 := single (acs := []) (i := dynamic) ha p36 rfl (by decide)
    (show step (dynamic) s36 = s39 from dynamicStep _ p36.frame.live) rfl ⟨rfl,rfl⟩
  let s42 := addResult s39 .rdx (get s39 .r8) 3
  have p42 : At e s42 42 := p39.add (d := .rdx) (by simp [kept,sysvCalleeSaved]) _ _
  have w39 := single (acs := []) (i := binReg .add .rdx .r8) ha p39 rfl (by decide)
    (show step (binReg .add .rdx .r8) s39 = s42 from addStep _ _ _ p39.frame.live) rfl ⟨rfl,rfl⟩
  let s45 := next (put s42 .r8 (get s42 .r9)) 3
  have p45 : At e s45 45 := (p42.write (d := .r8) (by simp [kept,sysvCalleeSaved]) _).next 3
  have w42 := single (acs := []) (i := copyReg .r8 .r9) ha p42 rfl (by decide)
    (show step (copyReg .r8 .r9) s42 = s45 from movStep _ _ _ p42.frame.live) rfl ⟨rfl,rfl⟩
  let s48 := byCountR s45 ((get s45 .rcx).toNat % 64)
  have p48 : At e s48 48 := p45.byCountRAt _
  have w45 := single (acs := []) (i := dynamicR) ha p45 rfl (by decide)
    (show step (dynamicR) s45 = s48 from dynamicRStep _ p45.frame.live) rfl ⟨rfl,rfl⟩
  have all := (((((w27.append w30).append w36).append w39).append w42).append w45)
  refine ⟨s48,p48,?_,?_,?_,?_,all⟩
  · skip
    simp (config := {decide := true}) only [readPutSame,readPutOther,readNext,readAdd,readSub,readShifted,readCountR,readMask,readReject,readUnite,readLower,readUpper,readCount,s30,s36,s39,s42,s45,s48,hv,hw,hi,hb,ht,hu] <;> rfl
  · skip
    simp (config := {decide := true}) only [readPutSame,readPutOther,readNext,readAdd,readSub,readShifted,readCountR,readMask,readReject,readUnite,readLower,readUpper,readCount,s30,s36,s39,s42,s45,s48,hv,hw,hi,hb,ht,hu] <;> rfl
  · skip
    simp (config := {decide := true}) only [readPutSame,readPutOther,readNext,readAdd,readSub,readShifted,readCountR,readMask,readReject,readUnite,readLower,readUpper,readCount,s30,s36,s39,s42,s45,s48,hv,hw,hi,hb,ht,hu] <;> rfl
  · skip
    simp (config := {decide := true}) only [readPutSame,readPutOther,readNext,readAdd,readSub,readShifted,readCountR,readMask,readReject,readUnite,readLower,readUpper,readCount,s30,s36,s39,s42,s45,s48,hv,hw,hi,hb,ht,hu] <;> rfl

end Lantern.Proofs.X86_64.lantern_ptc_at
