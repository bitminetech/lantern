import LanternProofs.X86_64.lantern_trie_hp.Header

namespace Lantern.Proofs.X86_64.lantern_trie_hp

open X86 Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.TrieHp Lantern.Models
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision (Word)

set_option maxRecDepth 4096
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

open Lantern.Proofs.TrieHp

def encodeTrace : List Nat := [110, 114, 117, 121, 124, 127]

theorem doEncode {e : Env} {m : Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) {s110 : Cpu}
    (p110 : At e s110 110)
    (hb : get s110 .rdx = addr (value m a))
    (hu : get s110 .rcx = pairs (addr (TrieHp.size m a)))
    (ht : get s110 .r9 = tag (addr (flag m a)) (addr (TrieHp.size m a)))
    (hi : get s110 .rax = encodedLength (pairs (addr (TrieHp.size m a))))
    (hv : get s110 .r8 = lead (pairs (addr (TrieHp.size m a)))) :
    ∃ t, At e t 130 ∧
      get t .rdx = addr (resultWord m a) ∧
      get t .r9 = addr (resultSize m a) ∧
      Fragment a.preset e s110 t encodeTrace [] := by
  let s114 := shifted s110 .shl .r8 8 (get s110 .r8 <<< 8) 4
  have p114 : At e s114 114 := p110.shiftedAt .shl (r := .r8) (by simp [kept,sysvCalleeSaved]) 8 _ 4
  have w110 := single (acs := []) (i := fixed .shl .r8 8 4) ha p110 rfl (by decide)
    (show step (fixed .shl .r8 8 4) s110 = s114 from shlStep _ .r8 8 8 4 p110.frame.live rfl (by decide)) rfl ⟨rfl,rfl⟩
  let s117 := addResult s114 .r8 (get s114 .r9) 3
  have p117 : At e s117 117 := p114.add (d := .r8) (by simp [kept,sysvCalleeSaved]) _ _
  have w114 := single (acs := []) (i := binReg .add .r8 .r9) ha p114 rfl (by decide)
    (show step (binReg .add .r8 .r9) s114 = s117 from addStep _ _ _ p114.frame.live) rfl ⟨rfl,rfl⟩
  let s121 := shifted s117 .shl .rcx 3 (get s117 .rcx <<< 3) 4
  have p121 : At e s121 121 := p117.shiftedAt .shl (r := .rcx) (by simp [kept,sysvCalleeSaved]) 3 _ 4
  have w117 := single (acs := []) (i := fixed .shl .rcx 3 4) ha p117 rfl (by decide)
    (show step (fixed .shl .rcx 3 4) s117 = s121 from shlStep _ .rcx 3 3 4 p117.frame.live rfl (by decide)) rfl ⟨rfl,rfl⟩
  let s124 := byCount s121 ((get s121 .rcx).toNat % 64)
  have p124 : At e s124 124 := p121.byCountAt _
  have w121 := single (acs := []) (i := dynamic) ha p121 rfl (by decide)
    (show step (dynamic) s121 = s124 from dynamicStep _ p121.frame.live) rfl ⟨rfl,rfl⟩
  let s127 := addResult s124 .rdx (get s124 .r8) 3
  have p127 : At e s127 127 := p124.add (d := .rdx) (by simp [kept,sysvCalleeSaved]) _ _
  have w124 := single (acs := []) (i := binReg .add .rdx .r8) ha p124 rfl (by decide)
    (show step (binReg .add .rdx .r8) s124 = s127 from addStep _ _ _ p124.frame.live) rfl ⟨rfl,rfl⟩
  let s130 := next (put s127 .r9 (get s127 .rax)) 3
  have p130 : At e s130 130 := (p127.write (d := .r9) (by simp [kept,sysvCalleeSaved]) _).next 3
  have w127 := single (acs := []) (i := copyReg .r9 .rax) ha p127 rfl (by decide)
    (show step (copyReg .r9 .rax) s127 = s130 from movStep _ _ _ p127.frame.live) rfl ⟨rfl,rfl⟩
  have all := (((((w110.append w114).append w117).append w121).append w124).append w127)
  refine ⟨s130,p130,?_,?_,all⟩
  · rw [← wordEq he]
    simp (config := {decide := true}) only [readPutSame,readPutOther,readNext,readAdd,readSub,readShifted,readCountR,readMask,readCount,s114,s117,s121,s124,s127,s130,hb,hu,ht,hi,hv] <;> rfl
  · rw [← lengthEq he]
    simp (config := {decide := true}) only [readPutSame,readPutOther,readNext,readAdd,readSub,readShifted,readCountR,readMask,readCount,s114,s117,s121,s124,s127,s130,hb,hu,ht,hi,hv] <;> rfl

end Lantern.Proofs.X86_64.lantern_trie_hp
