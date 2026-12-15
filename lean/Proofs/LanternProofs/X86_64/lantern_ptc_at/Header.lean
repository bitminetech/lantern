import LanternProofs.X86_64.lantern_ptc_at.Tag

namespace Lantern.Proofs.X86_64.lantern_ptc_at

open X86 Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.PtcAt Lantern.Models
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision (Word)

set_option maxRecDepth 4096
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

open Lantern.Proofs.PtcAt

def headerTrace : List Nat := [48, 51, 54, 57, 61, 64, 67, 73, 76, 79]

theorem doHeader {e : Env} {m : Memory} {a : Args}
    (ha : admitted e m a) {s48 : Cpu}
    (p48 : At e s48 48)
    (hb : get s48 .rdx = raw (addr (currentSlot m a)) (addr (requested m a)) (addr (Lantern.Reference.PtcAt.shift m a)))
    (hi : get s48 .rax = addr (forkEpoch m a))
    (hw : get s48 .r10 = (addr (currentSlot m a)) >>> amount (addr (Lantern.Reference.PtcAt.shift m a)))
    (hv : get s48 .r8 = (addr (requested m a)) >>> amount (addr (Lantern.Reference.PtcAt.shift m a))) :
    ∃ t, At e t 83 ∧
      get t .rdx = raw (addr (currentSlot m a)) (addr (requested m a)) (addr (Lantern.Reference.PtcAt.shift m a)) ∧
      get t .r9 = invalid (addr (currentSlot m a)) (addr (requested m a)) (addr (forkEpoch m a)) (addr (Lantern.Reference.PtcAt.shift m a)) ∧
      Fragment a.preset e s48 t headerTrace [] := by
  let s51 := next (put s48 .r9 (get s48 .r8)) 3
  have p51 : At e s51 51 := (p48.write (d := .r9) (by simp [kept,sysvCalleeSaved]) _).next 3
  have w48 := single (acs := []) (i := copyReg .r9 .r8) ha p48 rfl (by decide)
    (show step (copyReg .r9 .r8) s48 = s51 from movStep _ _ _ p48.frame.live) rfl ⟨rfl,rfl⟩
  let s54 := subResult s51 .r9 (get s51 .rax) 3
  have p54 : At e s54 54 := p51.sub (d := .r9) (by simp [kept,sysvCalleeSaved]) _ _
  have w51 := single (acs := []) (i := binReg .sub .r9 .rax) ha p51 rfl (by decide)
    (show step (binReg .sub .r9 .rax) s51 = s54 from subStep _ _ _ p51.frame.live) rfl ⟨rfl,rfl⟩
  let s57 := uniteResult s54
  have p57 : At e s57 57 := p54.unite
  have w54 := single (acs := []) (i := binReg .or .r9 .rax) ha p54 rfl (by decide)
    (show step (binReg .or .r9 .rax) s54 = s57 from uniteStep _ p54.frame.live) rfl ⟨rfl,rfl⟩
  let s61 := addResult s57 .r8 (1) 4
  have p61 : At e s61 61 := p57.add (d := .r8) (by simp [kept,sysvCalleeSaved]) _ _
  have w57 := single (acs := []) (i := binImm .add .r8 1) ha p57 rfl (by decide)
    (show step (binImm .add .r8 1) s57 = s61 from addImmStep _ _ _ p57.frame.live) rfl ⟨rfl,rfl⟩
  let s64 := subResult s61 .r8 (get s61 .r10) 3
  have p64 : At e s64 64 := p61.sub (d := .r8) (by simp [kept,sysvCalleeSaved]) _ _
  have w61 := single (acs := []) (i := binReg .sub .r8 .r10) ha p61 rfl (by decide)
    (show step (binReg .sub .r8 .r10) s61 = s64 from subStep _ _ _ p61.frame.live) rfl ⟨rfl,rfl⟩
  let s67 := lowerResult s64
  have p67 : At e s67 67 := p64.lower
  have w64 := single (acs := []) (i := binReg .or .r9 .r8) ha p64 rfl (by decide)
    (show step (binReg .or .r9 .r8) s64 = s67 from lowerStep _ p64.frame.live) rfl ⟨rfl,rfl⟩
  let s73 := next (put s67 .r10 (2)) 6
  have p73 : At e s73 73 := (p67.write (d := .r10) (by simp [kept,sysvCalleeSaved]) _).next 6
  have w67 := single (acs := []) (i := literal .r10 2 6) ha p67 rfl (by decide)
    (show step (literal .r10 2 6) s67 = s73 from literalStep _ _ _ _ p67.frame.live) rfl ⟨rfl,rfl⟩
  let s76 := subResult s73 .r10 (get s73 .r8) 3
  have p76 : At e s76 76 := p73.sub (d := .r10) (by simp [kept,sysvCalleeSaved]) _ _
  have w73 := single (acs := []) (i := binReg .sub .r10 .r8) ha p73 rfl (by decide)
    (show step (binReg .sub .r10 .r8) s73 = s76 from subStep _ _ _ p73.frame.live) rfl ⟨rfl,rfl⟩
  let s79 := upperResult s76
  have p79 : At e s79 79 := p76.upper
  have w76 := single (acs := []) (i := binReg .or .r9 .r10) ha p76 rfl (by decide)
    (show step (binReg .or .r9 .r10) s76 = s79 from upperStep _ p76.frame.live) rfl ⟨rfl,rfl⟩
  let s83 := shifted s79 .shr .r9 63 (get s79 .r9 >>> 63) 4
  have p83 : At e s83 83 := p79.shiftedAt .shr (r := .r9) (by simp [kept,sysvCalleeSaved]) 63 _ 4
  have w79 := single (acs := []) (i := fixed .shr .r9 63 4) ha p79 rfl (by decide)
    (show step (fixed .shr .r9 63 4) s79 = s83 from shrStep _ .r9 63 63 4 p79.frame.live rfl (by decide)) rfl ⟨rfl,rfl⟩
  have all := (((((((((w48.append w51).append w54).append w57).append w61).append w64).append w67).append w73).append w76).append w79)
  refine ⟨s83,p83,?_,?_,all⟩
  · skip
    simp (config := {decide := true}) only [readPutSame,readPutOther,readNext,readAdd,readSub,readShifted,readCountR,readMask,readReject,readUnite,readLower,readUpper,readCount,s51,s54,s57,s61,s64,s67,s73,s76,s79,s83,hb,hi,hw,hv] <;> rfl
  · skip
    simp (config := {decide := true}) only [readPutSame,readPutOther,readNext,readAdd,readSub,readShifted,readCountR,readMask,readReject,readUnite,readLower,readUpper,readCount,s51,s54,s57,s61,s64,s67,s73,s76,s79,s83,hb,hi,hw,hv] <;> rfl

end Lantern.Proofs.X86_64.lantern_ptc_at
