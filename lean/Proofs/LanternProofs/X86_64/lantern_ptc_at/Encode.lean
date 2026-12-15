import LanternProofs.X86_64.lantern_ptc_at.Header

namespace Lantern.Proofs.X86_64.lantern_ptc_at

open X86 Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.PtcAt Lantern.Models
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision (Word)

set_option maxRecDepth 4096
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

open Lantern.Proofs.PtcAt

def encodeTrace : List Nat := [83, 88, 91, 97, 100, 103, 108, 111]

theorem doEncode {e : Env} {m : Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) {s83 : Cpu}
    (p83 : At e s83 83)
    (hb : get s83 .rdx = raw (addr (currentSlot m a)) (addr (requested m a)) (addr (Lantern.Reference.PtcAt.shift m a)))
    (ht : get s83 .r9 = invalid (addr (currentSlot m a)) (addr (requested m a)) (addr (forkEpoch m a)) (addr (Lantern.Reference.PtcAt.shift m a))) :
    ∃ t, At e t 114 ∧
      get t .rdx = addr (resultWord m a) ∧
      get t .r9 = addr (resultSize m a) ∧
      Fragment a.preset e s83 t encodeTrace [] := by
  let s88 := next (put s83 .rax (0)) 5
  have p88 : At e s88 88 := (p83.write (d := .rax) (by simp [kept,sysvCalleeSaved]) _).next 5
  have w83 := single (acs := []) (i := literal .rax 0 5) ha p83 rfl (by decide)
    (show step (literal .rax 0 5) s83 = s88 from literalStep _ _ _ _ p83.frame.live) rfl ⟨rfl,rfl⟩
  let s91 := subResult s88 .rax (get s88 .r9) 3
  have p91 : At e s91 91 := p88.sub (d := .rax) (by simp [kept,sysvCalleeSaved]) _ _
  have w88 := single (acs := []) (i := binReg .sub .rax .r9) ha p88 rfl (by decide)
    (show step (binReg .sub .rax .r9) s88 = s91 from subStep _ _ _ p88.frame.live) rfl ⟨rfl,rfl⟩
  let s97 := next (put s91 .r10 (1)) 6
  have p97 : At e s97 97 := (p91.write (d := .r10) (by simp [kept,sysvCalleeSaved]) _).next 6
  have w91 := single (acs := []) (i := literal .r10 1 6) ha p91 rfl (by decide)
    (show step (literal .r10 1 6) s91 = s97 from literalStep _ _ _ _ p91.frame.live) rfl ⟨rfl,rfl⟩
  let s100 := subResult s97 .r9 (get s97 .r10) 3
  have p100 : At e s100 100 := p97.sub (d := .r9) (by simp [kept,sysvCalleeSaved]) _ _
  have w97 := single (acs := []) (i := binReg .sub .r9 .r10) ha p97 rfl (by decide)
    (show step (binReg .sub .r9 .r10) s97 = s100 from subStep _ _ _ p97.frame.live) rfl ⟨rfl,rfl⟩
  let s103 := maskResult s100
  have p103 : At e s103 103 := p100.mask
  have w100 := single (acs := []) (i := binReg .and .rdx .r9) ha p100 rfl (by decide)
    (show step (binReg .and .rdx .r9) s100 = s103 from maskStep _ p100.frame.live) rfl ⟨rfl,rfl⟩
  let s108 := next (put s103 .rcx (71)) 5
  have p108 : At e s108 108 := (p103.write (d := .rcx) (by simp [kept,sysvCalleeSaved]) _).next 5
  have w103 := single (acs := []) (i := literal .rcx 71 5) ha p103 rfl (by decide)
    (show step (literal .rcx 71 5) s103 = s108 from literalStep _ _ _ _ p103.frame.live) rfl ⟨rfl,rfl⟩
  let s111 := rejectResult s108
  have p111 : At e s111 111 := p108.reject
  have w108 := single (acs := []) (i := binReg .and .rax .rcx) ha p108 rfl (by decide)
    (show step (binReg .and .rax .rcx) s108 = s111 from rejectStep _ p108.frame.live) rfl ⟨rfl,rfl⟩
  let s114 := next (put s111 .r9 (get s111 .rax)) 3
  have p114 : At e s114 114 := (p111.write (d := .r9) (by simp [kept,sysvCalleeSaved]) _).next 3
  have w111 := single (acs := []) (i := copyReg .r9 .rax) ha p111 rfl (by decide)
    (show step (copyReg .r9 .rax) s111 = s114 from movStep _ _ _ p111.frame.live) rfl ⟨rfl,rfl⟩
  have all := (((((((w83.append w88).append w91).append w97).append w100).append w103).append w108).append w111)
  refine ⟨s114,p114,?_,?_,all⟩
  · rw [← (computed he).1]
    simp (config := {decide := true}) only [readPutSame,readPutOther,readNext,readAdd,readSub,readShifted,readCountR,readMask,readReject,readUnite,readLower,readUpper,readCount,s88,s91,s97,s100,s103,s108,s111,s114,hb,ht] <;> rfl
  · rw [← (computed he).2.1]
    simp (config := {decide := true}) only [readPutSame,readPutOther,readNext,readAdd,readSub,readShifted,readCountR,readMask,readReject,readUnite,readLower,readUpper,readCount,s88,s91,s97,s100,s103,s108,s111,s114,hb,ht] <;> rfl

end Lantern.Proofs.X86_64.lantern_ptc_at
