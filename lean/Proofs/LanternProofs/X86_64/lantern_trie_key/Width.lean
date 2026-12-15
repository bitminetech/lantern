import LanternProofs.X86_64.lantern_trie_key.Prefix

namespace Lantern.Proofs.X86_64.lantern_trie_key

open X86 Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.TrieKey Lantern.Models
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision (Word)

set_option maxRecDepth 4096
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

open Lantern.Proofs.TrieKey

def widthTrace : List Nat := [86, 89, 93, 97, 101, 104, 107, 111, 115, 119, 122, 125, 129, 133, 137]

theorem doWidth {e : Env} {m : Memory} {a : Args}
    (ha : admitted e m a) {s86 : Cpu}
    (p86 : At e s86 86)
    (hi : get s86 .rax = addr (index m a))
    (hb : get s86 .rdx = start (addr (index m a)))
    (ht : get s86 .r9 = high (addr (index m a)) + 3) :
    ∃ t, At e t 140 ∧
      get t .rax = addr (index m a) ∧
      get t .rdx = start (addr (index m a)) ∧
      get t .r9 = count (addr (index m a)) ∧
      Fragment a.preset e s86 t widthTrace [] := by
  let s89 := next (put s86 .r8 (get s86 .rax)) 3
  have p89 : At e s89 89 := (p86.write (d := .r8) (by simp [kept,sysvCalleeSaved]) _).next 3
  have w86 := single (acs := []) (i := copyReg .r8 .rax) ha p86 rfl (by decide)
    (show step (copyReg .r8 .rax) s86 = s89 from movStep _ _ _ p86.frame.live) rfl ⟨rfl,rfl⟩
  let s93 := shifted s89 .shr .r8 8 (get s89 .r8 >>> 8) 4
  have p93 : At e s93 93 := p89.shiftedAt .shr (r := .r8) (by simp [kept,sysvCalleeSaved]) 8 _ 4
  have w89 := single (acs := []) (i := fixed .shr .r8 8) ha p89 rfl (by decide)
    (show step (fixed .shr .r8 8) s89 = s93 from shrStep _ .r8 8 8 p89.frame.live rfl (by decide)) rfl ⟨rfl,rfl⟩
  let s97 := subResult s93 .r8 (1) 4
  have p97 : At e s97 97 := p93.sub (d := .r8) (by simp [kept,sysvCalleeSaved]) _ _
  have w93 := single (acs := []) (i := binImm .sub .r8 1) ha p93 rfl (by decide)
    (show step (binImm .sub .r8 1) s93 = s97 from subImmStep _ _ _ p93.frame.live) rfl ⟨rfl,rfl⟩
  let s101 := shifted s97 .shr .r8 63 (get s97 .r8 >>> 63) 4
  have p101 : At e s101 101 := p97.shiftedAt .shr (r := .r8) (by simp [kept,sysvCalleeSaved]) 63 _ 4
  have w97 := single (acs := []) (i := fixed .shr .r8 63) ha p97 rfl (by decide)
    (show step (fixed .shr .r8 63) s97 = s101 from shrStep _ .r8 63 63 p97.frame.live rfl (by decide)) rfl ⟨rfl,rfl⟩
  let s104 := subResult s101 .r9 (get s101 .r8) 3
  have p104 : At e s104 104 := p101.sub (d := .r9) (by simp [kept,sysvCalleeSaved]) _ _
  have w101 := single (acs := []) (i := binReg .sub .r9 .r8) ha p101 rfl (by decide)
    (show step (binReg .sub .r9 .r8) s101 = s104 from subStep _ _ _ p101.frame.live) rfl ⟨rfl,rfl⟩
  let s107 := next (put s104 .r8 (get s104 .rax)) 3
  have p107 : At e s107 107 := (p104.write (d := .r8) (by simp [kept,sysvCalleeSaved]) _).next 3
  have w104 := single (acs := []) (i := copyReg .r8 .rax) ha p104 rfl (by decide)
    (show step (copyReg .r8 .rax) s104 = s107 from movStep _ _ _ p104.frame.live) rfl ⟨rfl,rfl⟩
  let s111 := shifted s107 .shr .r8 16 (get s107 .r8 >>> 16) 4
  have p111 : At e s111 111 := p107.shiftedAt .shr (r := .r8) (by simp [kept,sysvCalleeSaved]) 16 _ 4
  have w107 := single (acs := []) (i := fixed .shr .r8 16) ha p107 rfl (by decide)
    (show step (fixed .shr .r8 16) s107 = s111 from shrStep _ .r8 16 16 p107.frame.live rfl (by decide)) rfl ⟨rfl,rfl⟩
  let s115 := subResult s111 .r8 (1) 4
  have p115 : At e s115 115 := p111.sub (d := .r8) (by simp [kept,sysvCalleeSaved]) _ _
  have w111 := single (acs := []) (i := binImm .sub .r8 1) ha p111 rfl (by decide)
    (show step (binImm .sub .r8 1) s111 = s115 from subImmStep _ _ _ p111.frame.live) rfl ⟨rfl,rfl⟩
  let s119 := shifted s115 .shr .r8 63 (get s115 .r8 >>> 63) 4
  have p119 : At e s119 119 := p115.shiftedAt .shr (r := .r8) (by simp [kept,sysvCalleeSaved]) 63 _ 4
  have w115 := single (acs := []) (i := fixed .shr .r8 63) ha p115 rfl (by decide)
    (show step (fixed .shr .r8 63) s115 = s119 from shrStep _ .r8 63 63 p115.frame.live rfl (by decide)) rfl ⟨rfl,rfl⟩
  let s122 := subResult s119 .r9 (get s119 .r8) 3
  have p122 : At e s122 122 := p119.sub (d := .r9) (by simp [kept,sysvCalleeSaved]) _ _
  have w119 := single (acs := []) (i := binReg .sub .r9 .r8) ha p119 rfl (by decide)
    (show step (binReg .sub .r9 .r8) s119 = s122 from subStep _ _ _ p119.frame.live) rfl ⟨rfl,rfl⟩
  let s125 := next (put s122 .r8 (get s122 .rax)) 3
  have p125 : At e s125 125 := (p122.write (d := .r8) (by simp [kept,sysvCalleeSaved]) _).next 3
  have w122 := single (acs := []) (i := copyReg .r8 .rax) ha p122 rfl (by decide)
    (show step (copyReg .r8 .rax) s122 = s125 from movStep _ _ _ p122.frame.live) rfl ⟨rfl,rfl⟩
  let s129 := shifted s125 .shr .r8 24 (get s125 .r8 >>> 24) 4
  have p129 : At e s129 129 := p125.shiftedAt .shr (r := .r8) (by simp [kept,sysvCalleeSaved]) 24 _ 4
  have w125 := single (acs := []) (i := fixed .shr .r8 24) ha p125 rfl (by decide)
    (show step (fixed .shr .r8 24) s125 = s129 from shrStep _ .r8 24 24 p125.frame.live rfl (by decide)) rfl ⟨rfl,rfl⟩
  let s133 := subResult s129 .r8 (1) 4
  have p133 : At e s133 133 := p129.sub (d := .r8) (by simp [kept,sysvCalleeSaved]) _ _
  have w129 := single (acs := []) (i := binImm .sub .r8 1) ha p129 rfl (by decide)
    (show step (binImm .sub .r8 1) s129 = s133 from subImmStep _ _ _ p129.frame.live) rfl ⟨rfl,rfl⟩
  let s137 := shifted s133 .shr .r8 63 (get s133 .r8 >>> 63) 4
  have p137 : At e s137 137 := p133.shiftedAt .shr (r := .r8) (by simp [kept,sysvCalleeSaved]) 63 _ 4
  have w133 := single (acs := []) (i := fixed .shr .r8 63) ha p133 rfl (by decide)
    (show step (fixed .shr .r8 63) s133 = s137 from shrStep _ .r8 63 63 p133.frame.live rfl (by decide)) rfl ⟨rfl,rfl⟩
  let s140 := subResult s137 .r9 (get s137 .r8) 3
  have p140 : At e s140 140 := p137.sub (d := .r9) (by simp [kept,sysvCalleeSaved]) _ _
  have w137 := single (acs := []) (i := binReg .sub .r9 .r8) ha p137 rfl (by decide)
    (show step (binReg .sub .r9 .r8) s137 = s140 from subStep _ _ _ p137.frame.live) rfl ⟨rfl,rfl⟩
  have all := ((((((((((((((w86.append w89).append w93).append w97).append w101).append w104).append w107).append w111).append w115).append w119).append w122).append w125).append w129).append w133).append w137)
  refine ⟨s140,p140,?_,?_,?_,all⟩
  · skip
    simp (config := {decide := true}) only [readPutSame,readPutOther,readNext,readAdd,readSub,readShifted,readUnite,readMask,readCount,s89,s93,s97,s101,s104,s107,s111,s115,s119,s122,s125,s129,s133,s137,s140,hi,hb,ht] <;> rfl
  · skip
    simp (config := {decide := true}) only [readPutSame,readPutOther,readNext,readAdd,readSub,readShifted,readUnite,readMask,readCount,s89,s93,s97,s101,s104,s107,s111,s115,s119,s122,s125,s129,s133,s137,s140,hi,hb,ht] <;> rfl
  · skip
    simp (config := {decide := true}) only [readPutSame,readPutOther,readNext,readAdd,readSub,readShifted,readUnite,readMask,readCount,s89,s93,s97,s101,s104,s107,s111,s115,s119,s122,s125,s129,s133,s137,s140,hi,hb,ht] <;> rfl

end Lantern.Proofs.X86_64.lantern_trie_key
