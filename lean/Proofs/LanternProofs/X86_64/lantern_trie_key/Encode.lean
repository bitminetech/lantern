import LanternProofs.X86_64.lantern_trie_key.Width

namespace Lantern.Proofs.X86_64.lantern_trie_key

open X86 Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.TrieKey Lantern.Models
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision (Word)

set_option maxRecDepth 4096
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

open Lantern.Proofs.TrieKey

def encodeTrace : List Nat := [140, 143, 147, 150, 154, 159, 162, 165, 168, 171, 175]

theorem doEncode {e : Env} {m : Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) {s140 : Cpu}
    (p140 : At e s140 140)
    (hi : get s140 .rax = addr (index m a))
    (hb : get s140 .rdx = start (addr (index m a)))
    (ht : get s140 .r9 = count (addr (index m a))) :
    ∃ t, At e t 178 ∧
      get t .rdx = addr (key m a) ∧
      get t .r9 = addr (nibbles m a) ∧
      get t .rax = addr (index m a) ∧
      Fragment a.preset e s140 t encodeTrace [] := by
  let s143 := addResult s140 .rdx (get s140 .r9) 3
  have p143 : At e s143 143 := p140.add (d := .rdx) (by simp [kept,sysvCalleeSaved]) _ _
  have w140 := single (acs := []) (i := binReg .add .rdx .r9) ha p140 rfl (by decide)
    (show step (binReg .add .rdx .r9) s140 = s143 from addStep _ _ _ p140.frame.live) rfl ⟨rfl,rfl⟩
  let s147 := shifted s143 .shl .rdx 56 (get s143 .rdx <<< 56) 4
  have p147 : At e s147 147 := p143.shiftedAt .shl (r := .rdx) (by simp [kept,sysvCalleeSaved]) 56 _ 4
  have w143 := single (acs := []) (i := fixed .shl .rdx 56) ha p143 rfl (by decide)
    (show step (fixed .shl .rdx 56) s143 = s147 from shlStep _ .rdx 56 56 p143.frame.live rfl (by decide)) rfl ⟨rfl,rfl⟩
  let s150 := next (put s147 .r8 (get s147 .r9)) 3
  have p150 : At e s150 150 := (p147.write (d := .r8) (by simp [kept,sysvCalleeSaved]) _).next 3
  have w147 := single (acs := []) (i := copyReg .r8 .r9) ha p147 rfl (by decide)
    (show step (copyReg .r8 .r9) s147 = s150 from movStep _ _ _ p147.frame.live) rfl ⟨rfl,rfl⟩
  let s154 := shifted s150 .shl .r8 3 (get s150 .r8 <<< 3) 4
  have p154 : At e s154 154 := p150.shiftedAt .shl (r := .r8) (by simp [kept,sysvCalleeSaved]) 3 _ 4
  have w150 := single (acs := []) (i := fixed .shl .r8 3) ha p150 rfl (by decide)
    (show step (fixed .shl .r8 3) s150 = s154 from shlStep _ .r8 3 3 p150.frame.live rfl (by decide)) rfl ⟨rfl,rfl⟩
  let s159 := next (put s154 .rcx (56)) 5
  have p159 : At e s159 159 := (p154.write (d := .rcx) (by simp [kept,sysvCalleeSaved]) _).next 5
  have w154 := single (acs := []) (i := literal .rcx 56 5) ha p154 rfl (by decide)
    (show step (literal .rcx 56 5) s154 = s159 from literalStep _ _ _ _ p154.frame.live) rfl ⟨rfl,rfl⟩
  let s162 := subResult s159 .rcx (get s159 .r8) 3
  have p162 : At e s162 162 := p159.sub (d := .rcx) (by simp [kept,sysvCalleeSaved]) _ _
  have w159 := single (acs := []) (i := binReg .sub .rcx .r8) ha p159 rfl (by decide)
    (show step (binReg .sub .rcx .r8) s159 = s162 from subStep _ _ _ p159.frame.live) rfl ⟨rfl,rfl⟩
  let s165 := next (put s162 .r8 (get s162 .rax)) 3
  have p165 : At e s165 165 := (p162.write (d := .r8) (by simp [kept,sysvCalleeSaved]) _).next 3
  have w162 := single (acs := []) (i := copyReg .r8 .rax) ha p162 rfl (by decide)
    (show step (copyReg .r8 .rax) s162 = s165 from movStep _ _ _ p162.frame.live) rfl ⟨rfl,rfl⟩
  let s168 := byCount s165 ((get s165 .rcx).toNat % 64)
  have p168 : At e s168 168 := p165.byCountAt _
  have w165 := single (acs := []) (i := dynamic) ha p165 rfl (by decide)
    (show step (dynamic) s165 = s168 from dynamicStep _ p165.frame.live) rfl ⟨rfl,rfl⟩
  let s171 := uniteResult s168
  have p171 : At e s171 171 := p168.unite
  have w168 := single (acs := []) (i := binReg .or .rdx .r8) ha p168 rfl (by decide)
    (show step (binReg .or .rdx .r8) s168 = s171 from uniteStep _ p168.frame.live) rfl ⟨rfl,rfl⟩
  let s175 := addResult s171 .r9 (1) 4
  have p175 : At e s175 175 := p171.add (d := .r9) (by simp [kept,sysvCalleeSaved]) _ _
  have w171 := single (acs := []) (i := binImm .add .r9 1) ha p171 rfl (by decide)
    (show step (binImm .add .r9 1) s171 = s175 from addImmStep _ _ _ p171.frame.live) rfl ⟨rfl,rfl⟩
  let s178 := addResult s175 .r9 (get s175 .r9) 3
  have p178 : At e s178 178 := p175.add (d := .r9) (by simp [kept,sysvCalleeSaved]) _ _
  have w175 := single (acs := []) (i := binReg .add .r9 .r9) ha p175 rfl (by decide)
    (show step (binReg .add .r9 .r9) s175 = s178 from addStep _ _ _ p175.frame.live) rfl ⟨rfl,rfl⟩
  have all := ((((((((((w140.append w143).append w147).append w150).append w154).append w159).append w162).append w165).append w168).append w171).append w175)
  refine ⟨s178,p178,?_,?_,?_,all⟩
  · unfold key
    rw [← keyEq (indexBound he)]
    simp (config := {decide := true}) only [readPutSame,readPutOther,readNext,readAdd,readSub,readShifted,readUnite,readMask,readCount,s143,s147,s150,s154,s159,s162,s165,s168,s171,s175,s178,hi,hb,ht] <;> rfl
  · rw [← nibbleEq he]
    simp (config := {decide := true}) only [readPutSame,readPutOther,readNext,readAdd,readSub,readShifted,readUnite,readMask,readCount,s143,s147,s150,s154,s159,s162,s165,s168,s171,s175,s178,hi,hb,ht] <;> rfl
  · skip
    simp (config := {decide := true}) only [readPutSame,readPutOther,readNext,readAdd,readSub,readShifted,readUnite,readMask,readCount,s143,s147,s150,s154,s159,s162,s165,s168,s171,s175,s178,hi,hb,ht] <;> rfl

end Lantern.Proofs.X86_64.lantern_trie_key
