import LanternProofs.X86_64.lantern_trie_hp.Tag

namespace Lantern.Proofs.X86_64.lantern_trie_hp

open X86 Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.TrieHp Lantern.Models
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision (Word)

set_option maxRecDepth 4096
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

open Lantern.Proofs.TrieHp

def headerTrace : List Nat := [68, 73, 76, 80, 86, 89, 92, 96, 99, 103, 107]

theorem doHeader {e : Env} {m : Memory} {a : Args}
    (ha : admitted e m a) {s68 : Cpu}
    (p68 : At e s68 68)
    (hb : get s68 .rdx = addr (value m a))
    (hu : get s68 .rcx = pairs (addr (TrieHp.size m a)))
    (ht : get s68 .r9 = tag (addr (flag m a)) (addr (TrieHp.size m a))) :
    ∃ t, At e t 110 ∧
      get t .rdx = addr (value m a) ∧
      get t .rcx = pairs (addr (TrieHp.size m a)) ∧
      get t .r9 = tag (addr (flag m a)) (addr (TrieHp.size m a)) ∧
      get t .rax = encodedLength (pairs (addr (TrieHp.size m a))) ∧
      get t .r8 = lead (pairs (addr (TrieHp.size m a))) ∧
      Fragment a.preset e s68 t headerTrace [] := by
  let s73 := next (put s68 .rax (0)) 5
  have p73 : At e s73 73 := (p68.write (d := .rax) (by simp [kept,sysvCalleeSaved]) _).next 5
  have w68 := single (acs := []) (i := literal .rax 0 5) ha p68 rfl (by decide)
    (show step (literal .rax 0 5) s68 = s73 from literalStep _ _ _ _ p68.frame.live) rfl ⟨rfl,rfl⟩
  let s76 := subResult s73 .rax (get s73 .rcx) 3
  have p76 : At e s76 76 := p73.sub (d := .rax) (by simp [kept,sysvCalleeSaved]) _ _
  have w73 := single (acs := []) (i := binReg .sub .rax .rcx) ha p73 rfl (by decide)
    (show step (binReg .sub .rax .rcx) s73 = s76 from subStep _ _ _ p73.frame.live) rfl ⟨rfl,rfl⟩
  let s80 := shifted s76 .shr .rax 63 (get s76 .rax >>> 63) 4
  have p80 : At e s80 80 := p76.shiftedAt .shr (r := .rax) (by simp [kept,sysvCalleeSaved]) 63 _ 4
  have w76 := single (acs := []) (i := fixed .shr .rax 63 4) ha p76 rfl (by decide)
    (show step (fixed .shr .rax 63 4) s76 = s80 from shrStep _ .rax 63 63 4 p76.frame.live rfl (by decide)) rfl ⟨rfl,rfl⟩
  let s86 := next (put s80 .r10 (0)) 6
  have p86 : At e s86 86 := (p80.write (d := .r10) (by simp [kept,sysvCalleeSaved]) _).next 6
  have w80 := single (acs := []) (i := literal .r10 0 6) ha p80 rfl (by decide)
    (show step (literal .r10 0 6) s80 = s86 from literalStep _ _ _ _ p80.frame.live) rfl ⟨rfl,rfl⟩
  let s89 := subResult s86 .r10 (get s86 .rax) 3
  have p89 : At e s89 89 := p86.sub (d := .r10) (by simp [kept,sysvCalleeSaved]) _ _
  have w86 := single (acs := []) (i := binReg .sub .r10 .rax) ha p86 rfl (by decide)
    (show step (binReg .sub .r10 .rax) s86 = s89 from subStep _ _ _ p86.frame.live) rfl ⟨rfl,rfl⟩
  let s92 := next (put s89 .r8 (get s89 .rcx)) 3
  have p92 : At e s92 92 := (p89.write (d := .r8) (by simp [kept,sysvCalleeSaved]) _).next 3
  have w89 := single (acs := []) (i := copyReg .r8 .rcx) ha p89 rfl (by decide)
    (show step (copyReg .r8 .rcx) s89 = s92 from movStep _ _ _ p89.frame.live) rfl ⟨rfl,rfl⟩
  let s96 := addResult s92 .r8 (1) 4
  have p96 : At e s96 96 := p92.add (d := .r8) (by simp [kept,sysvCalleeSaved]) _ _
  have w92 := single (acs := []) (i := binImm .add .r8 1) ha p92 rfl (by decide)
    (show step (binImm .add .r8 1) s92 = s96 from addImmStep _ _ _ p92.frame.live) rfl ⟨rfl,rfl⟩
  let s99 := addResult s96 .rax (get s96 .r8) 3
  have p99 : At e s99 99 := p96.add (d := .rax) (by simp [kept,sysvCalleeSaved]) _ _
  have w96 := single (acs := []) (i := binReg .add .rax .r8) ha p96 rfl (by decide)
    (show step (binReg .add .rax .r8) s96 = s99 from addStep _ _ _ p96.frame.live) rfl ⟨rfl,rfl⟩
  let s103 := addResult s99 .r8 (127) 4
  have p103 : At e s103 103 := p99.add (d := .r8) (by simp [kept,sysvCalleeSaved]) _ _
  have w99 := single (acs := []) (i := binImm .add .r8 127) ha p99 rfl (by decide)
    (show step (binImm .add .r8 127) s99 = s103 from addImmStep _ _ _ p99.frame.live) rfl ⟨rfl,rfl⟩
  let s107 := addResult s103 .r8 (1) 4
  have p107 : At e s107 107 := p103.add (d := .r8) (by simp [kept,sysvCalleeSaved]) _ _
  have w103 := single (acs := []) (i := binImm .add .r8 1) ha p103 rfl (by decide)
    (show step (binImm .add .r8 1) s103 = s107 from addImmStep _ _ _ p103.frame.live) rfl ⟨rfl,rfl⟩
  let s110 := maskResult s107
  have p110 : At e s110 110 := p107.mask
  have w107 := single (acs := []) (i := binReg .and .r8 .r10) ha p107 rfl (by decide)
    (show step (binReg .and .r8 .r10) s107 = s110 from maskStep _ p107.frame.live) rfl ⟨rfl,rfl⟩
  have all := ((((((((((w68.append w73).append w76).append w80).append w86).append w89).append w92).append w96).append w99).append w103).append w107)
  refine ⟨s110,p110,?_,?_,?_,?_,?_,all⟩
  · skip
    simp (config := {decide := true}) only [readPutSame,readPutOther,readNext,readAdd,readSub,readShifted,readCountR,readMask,readCount,s73,s76,s80,s86,s89,s92,s96,s99,s103,s107,s110,hb,hu,ht] <;> rfl
  · skip
    simp (config := {decide := true}) only [readPutSame,readPutOther,readNext,readAdd,readSub,readShifted,readCountR,readMask,readCount,s73,s76,s80,s86,s89,s92,s96,s99,s103,s107,s110,hb,hu,ht] <;> rfl
  · skip
    simp (config := {decide := true}) only [readPutSame,readPutOther,readNext,readAdd,readSub,readShifted,readCountR,readMask,readCount,s73,s76,s80,s86,s89,s92,s96,s99,s103,s107,s110,hb,hu,ht] <;> rfl
  · skip
    simp (config := {decide := true}) only [readPutSame,readPutOther,readNext,readAdd,readSub,readShifted,readCountR,readMask,readCount,s73,s76,s80,s86,s89,s92,s96,s99,s103,s107,s110,hb,hu,ht] <;> rfl
  · skip
    simp (config := {decide := true}) only [readPutSame,readPutOther,readNext,readAdd,readSub,readShifted,readCountR,readMask,readCount,s73,s76,s80,s86,s89,s92,s96,s99,s103,s107,s110,hb,hu,ht] <;> rfl

end Lantern.Proofs.X86_64.lantern_trie_hp
