import LanternProofs.X86_64.lantern_trie_key.Rotate

namespace Lantern.Proofs.X86_64.lantern_trie_key

open X86 Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.TrieKey Lantern.Models
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision (Word)

set_option maxRecDepth 4096
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

open Lantern.Proofs.TrieKey

def prefixTrace : List Nat := [49, 54, 57, 61, 64, 68, 71, 75, 79, 82]

theorem doPrefix {e : Env} {m : Memory} {a : Args}
    (ha : admitted e m a) {s49 : Cpu}
    (p49 : At e s49 49)
    (hi : get s49 .rax = addr (index m a)) :
    ∃ t, At e t 86 ∧
      get t .rax = addr (index m a) ∧
      get t .rdx = start (addr (index m a)) ∧
      get t .r9 = high (addr (index m a)) + 3 ∧
      Fragment a.preset e s49 t prefixTrace [] := by
  let s54 := next (put s49 .rdx (127)) 5
  have p54 : At e s54 54 := (p49.write (d := .rdx) (by simp [kept,sysvCalleeSaved]) _).next 5
  have w49 := single (acs := []) (i := literal .rdx 127 5) ha p49 rfl (by decide)
    (show step (literal .rdx 127 5) s49 = s54 from literalStep _ _ _ _ p49.frame.live) rfl ⟨rfl,rfl⟩
  let s57 := subResult s54 .rdx (get s54 .rax) 3
  have p57 : At e s57 57 := p54.sub (d := .rdx) (by simp [kept,sysvCalleeSaved]) _ _
  have w54 := single (acs := []) (i := binReg .sub .rdx .rax) ha p54 rfl (by decide)
    (show step (binReg .sub .rdx .rax) s54 = s57 from subStep _ _ _ p54.frame.live) rfl ⟨rfl,rfl⟩
  let s61 := shifted s57 .shr .rdx 63 (get s57 .rdx >>> 63) 4
  have p61 : At e s61 61 := p57.shiftedAt .shr (r := .rdx) (by simp [kept,sysvCalleeSaved]) 63 _ 4
  have w57 := single (acs := []) (i := fixed .shr .rdx 63) ha p57 rfl (by decide)
    (show step (fixed .shr .rdx 63) s57 = s61 from shrStep _ .rdx 63 63 p57.frame.live rfl (by decide)) rfl ⟨rfl,rfl⟩
  let s64 := next (put s61 .r9 (get s61 .rdx)) 3
  have p64 : At e s64 64 := (p61.write (d := .r9) (by simp [kept,sysvCalleeSaved]) _).next 3
  have w61 := single (acs := []) (i := copyReg .r9 .rdx) ha p61 rfl (by decide)
    (show step (copyReg .r9 .rdx) s61 = s64 from movStep _ _ _ p61.frame.live) rfl ⟨rfl,rfl⟩
  let s68 := addResult s64 .r9 (3) 4
  have p68 : At e s68 68 := p64.add (d := .r9) (by simp [kept,sysvCalleeSaved]) _ _
  have w64 := single (acs := []) (i := binImm .add .r9 3) ha p64 rfl (by decide)
    (show step (binImm .add .r9 3) s64 = s68 from addImmStep _ _ _ p64.frame.live) rfl ⟨rfl,rfl⟩
  let s71 := next (put s68 .r8 (get s68 .rax)) 3
  have p71 : At e s71 71 := (p68.write (d := .r8) (by simp [kept,sysvCalleeSaved]) _).next 3
  have w68 := single (acs := []) (i := copyReg .r8 .rax) ha p68 rfl (by decide)
    (show step (copyReg .r8 .rax) s68 = s71 from movStep _ _ _ p68.frame.live) rfl ⟨rfl,rfl⟩
  let s75 := subResult s71 .r8 (1) 4
  have p75 : At e s75 75 := p71.sub (d := .r8) (by simp [kept,sysvCalleeSaved]) _ _
  have w71 := single (acs := []) (i := binImm .sub .r8 1) ha p71 rfl (by decide)
    (show step (binImm .sub .r8 1) s71 = s75 from subImmStep _ _ _ p71.frame.live) rfl ⟨rfl,rfl⟩
  let s79 := shifted s75 .shr .r8 63 (get s75 .r8 >>> 63) 4
  have p79 : At e s79 79 := p75.shiftedAt .shr (r := .r8) (by simp [kept,sysvCalleeSaved]) 63 _ 4
  have w75 := single (acs := []) (i := fixed .shr .r8 63) ha p75 rfl (by decide)
    (show step (fixed .shr .r8 63) s75 = s79 from shrStep _ .r8 63 63 p75.frame.live rfl (by decide)) rfl ⟨rfl,rfl⟩
  let s82 := addResult s79 .rdx (get s79 .r8) 3
  have p82 : At e s82 82 := p79.add (d := .rdx) (by simp [kept,sysvCalleeSaved]) _ _
  have w79 := single (acs := []) (i := binReg .add .rdx .r8) ha p79 rfl (by decide)
    (show step (binReg .add .rdx .r8) s79 = s82 from addStep _ _ _ p79.frame.live) rfl ⟨rfl,rfl⟩
  let s86 := shifted s82 .shl .rdx 7 (get s82 .rdx <<< 7) 4
  have p86 : At e s86 86 := p82.shiftedAt .shl (r := .rdx) (by simp [kept,sysvCalleeSaved]) 7 _ 4
  have w82 := single (acs := []) (i := fixed .shl .rdx 7) ha p82 rfl (by decide)
    (show step (fixed .shl .rdx 7) s82 = s86 from shlStep _ .rdx 7 7 p82.frame.live rfl (by decide)) rfl ⟨rfl,rfl⟩
  have all := (((((((((w49.append w54).append w57).append w61).append w64).append w68).append w71).append w75).append w79).append w82)
  refine ⟨s86,p86,?_,?_,?_,all⟩
  · skip
    simp (config := {decide := true}) only [readPutSame,readPutOther,readNext,readAdd,readSub,readShifted,readUnite,readMask,readCount,s54,s57,s61,s64,s68,s71,s75,s79,s82,s86,hi] <;> rfl
  · skip
    simp (config := {decide := true}) only [readPutSame,readPutOther,readNext,readAdd,readSub,readShifted,readUnite,readMask,readCount,s54,s57,s61,s64,s68,s71,s75,s79,s82,s86,hi] <;> rfl
  · skip
    simp (config := {decide := true}) only [readPutSame,readPutOther,readNext,readAdd,readSub,readShifted,readUnite,readMask,readCount,s54,s57,s61,s64,s68,s71,s75,s79,s82,s86,hi] <;> rfl

end Lantern.Proofs.X86_64.lantern_trie_key
