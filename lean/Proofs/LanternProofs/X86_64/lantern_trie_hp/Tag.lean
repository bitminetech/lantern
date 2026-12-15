import LanternProofs.X86_64.lantern_trie_hp.Slice

namespace Lantern.Proofs.X86_64.lantern_trie_hp

open X86 Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.TrieHp Lantern.Models
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision (Word)

set_option maxRecDepth 4096
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

open Lantern.Proofs.TrieHp

def tagTrace : List Nat := [49, 52, 55, 58, 61, 64]

theorem doTag {e : Env} {m : Memory} {a : Args}
    (ha : admitted e m a) {s49 : Cpu}
    (p49 : At e s49 49)
    (hi : get s49 .rax = addr (TrieHp.size m a))
    (ht : get s49 .r9 = addr (flag m a))
    (hb : get s49 .rdx = addr (value m a)) :
    ∃ t, At e t 68 ∧
      get t .rdx = addr (value m a) ∧
      get t .rcx = pairs (addr (TrieHp.size m a)) ∧
      get t .r9 = tag (addr (flag m a)) (addr (TrieHp.size m a)) ∧
      Fragment a.preset e s49 t tagTrace [] := by
  let s52 := next (put s49 .rcx (get s49 .rax)) 3
  have p52 : At e s52 52 := (p49.write (d := .rcx) (by simp [kept,sysvCalleeSaved]) _).next 3
  have w49 := single (acs := []) (i := copyReg .rcx .rax) ha p49 rfl (by decide)
    (show step (copyReg .rcx .rax) s49 = s52 from movStep _ _ _ p49.frame.live) rfl ⟨rfl,rfl⟩
  let s55 := shifted s52 .shr .rcx 1 (get s52 .rcx >>> 1) 3
  have p55 : At e s55 55 := p52.shiftedAt .shr (r := .rcx) (by simp [kept,sysvCalleeSaved]) 1 _ 3
  have w52 := single (acs := []) (i := fixed .shr .rcx 1 3) ha p52 rfl (by decide)
    (show step (fixed .shr .rcx 1 3) s52 = s55 from shrStep _ .rcx 1 1 3 p52.frame.live rfl (by decide)) rfl ⟨rfl,rfl⟩
  let s58 := subResult s55 .rax (get s55 .rcx) 3
  have p58 : At e s58 58 := p55.sub (d := .rax) (by simp [kept,sysvCalleeSaved]) _ _
  have w55 := single (acs := []) (i := binReg .sub .rax .rcx) ha p55 rfl (by decide)
    (show step (binReg .sub .rax .rcx) s55 = s58 from subStep _ _ _ p55.frame.live) rfl ⟨rfl,rfl⟩
  let s61 := subResult s58 .rax (get s58 .rcx) 3
  have p61 : At e s61 61 := p58.sub (d := .rax) (by simp [kept,sysvCalleeSaved]) _ _
  have w58 := single (acs := []) (i := binReg .sub .rax .rcx) ha p58 rfl (by decide)
    (show step (binReg .sub .rax .rcx) s58 = s61 from subStep _ _ _ p58.frame.live) rfl ⟨rfl,rfl⟩
  let s64 := addResult s61 .r9 (get s61 .rax) 3
  have p64 : At e s64 64 := p61.add (d := .r9) (by simp [kept,sysvCalleeSaved]) _ _
  have w61 := single (acs := []) (i := binReg .add .r9 .rax) ha p61 rfl (by decide)
    (show step (binReg .add .r9 .rax) s61 = s64 from addStep _ _ _ p61.frame.live) rfl ⟨rfl,rfl⟩
  let s68 := shifted s64 .shl .r9 4 (get s64 .r9 <<< 4) 4
  have p68 : At e s68 68 := p64.shiftedAt .shl (r := .r9) (by simp [kept,sysvCalleeSaved]) 4 _ 4
  have w64 := single (acs := []) (i := fixed .shl .r9 4 4) ha p64 rfl (by decide)
    (show step (fixed .shl .r9 4 4) s64 = s68 from shlStep _ .r9 4 4 4 p64.frame.live rfl (by decide)) rfl ⟨rfl,rfl⟩
  have all := (((((w49.append w52).append w55).append w58).append w61).append w64)
  refine ⟨s68,p68,?_,?_,?_,all⟩
  · skip
    simp (config := {decide := true}) only [readPutSame,readPutOther,readNext,readAdd,readSub,readShifted,readCountR,readMask,readCount,s52,s55,s58,s61,s64,s68,hi,ht,hb] <;> rfl
  · skip
    simp (config := {decide := true}) only [readPutSame,readPutOther,readNext,readAdd,readSub,readShifted,readCountR,readMask,readCount,s52,s55,s58,s61,s64,s68,hi,ht,hb] <;> rfl
  · skip
    simp (config := {decide := true}) only [readPutSame,readPutOther,readNext,readAdd,readSub,readShifted,readCountR,readMask,readCount,s52,s55,s58,s61,s64,s68,hi,ht,hb] <;> rfl

end Lantern.Proofs.X86_64.lantern_trie_hp
