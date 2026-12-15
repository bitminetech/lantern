import LanternProofs.ARM64.lantern_trie_key.Width

namespace Lantern.Proofs.ARM64.lantern_trie_key

open Arm64 Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.TrieKey Lantern.Models
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision (Word)

set_option maxRecDepth 4096
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

open Lantern.Proofs.TrieKey

def encodeTrace (e : Env) :=
  [quietEvent e 39,
   quietEvent e 40,
   quietEvent e 41,
   quietEvent e 42,
   quietEvent e 43,
   quietEvent e 44,
   quietEvent e 45,
   quietEvent e 46,
   quietEvent e 47,
   quietEvent e 48,
   quietEvent e 49]

theorem doEncode {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) {s39 : State}
    (p39 : At e s39 39)
    (hi : get s39 10 = addr (index m a))
    (hb : get s39 12 = start (addr (index m a)))
    (ht : get s39 11 = count (addr (index m a))) :
    ∃ t, At e t 50 ∧
      get t 12 = addr (key m a) ∧
      get t 11 = addr (nibbles m a) ∧
      get t 10 = addr (index m a) ∧
      Fragment e s39 t (encodeTrace e) := by
  let s40 := (put s39 12 (get s39 12 + get s39 11)).advancePC
  have p40 : At e s40 40 := (p39.write (d := 12) (by decide) _).next
  have w39 := quietStep (i := ⟨39,by decide⟩) ha p39.frame p39.pc rfl rfl
    (show eval a.preset e.prog 39 s39 = s40 from addRegStep ..) ⟨rfl,rfl⟩
  let s41 := (put s40 12 (get s40 12 <<< 56)).advancePC
  have p41 : At e s41 41 := (p40.write (d := 12) (by decide) _).next
  have w40 := quietStep (i := ⟨40,by decide⟩) ha p40.frame p40.pc rfl rfl
    (show eval a.preset e.prog 40 s40 = s41 from rfl) ⟨rfl,rfl⟩
  let s42 := (put s41 14 (get s41 11)).advancePC
  have p42 : At e s42 42 := (p41.write (d := 14) (by decide) _).next
  have w41 := quietStep (i := ⟨41,by decide⟩) ha p41.frame p41.pc rfl rfl
    (show eval a.preset e.prog 41 s41 = s42 from regCopy _ _ 14 11) ⟨rfl,rfl⟩
  let s43 := (put s42 14 (get s42 14 <<< 3)).advancePC
  have p43 : At e s43 43 := (p42.write (d := 14) (by decide) _).next
  have w42 := quietStep (i := ⟨42,by decide⟩) ha p42.frame p42.pc rfl rfl
    (show eval a.preset e.prog 42 s42 = s43 from rfl) ⟨rfl,rfl⟩
  let s44 := (put s43 13 (56)).advancePC
  have p44 : At e s44 44 := (p43.write (d := 13) (by decide) _).next
  have w43 := quietStep (i := ⟨43,by decide⟩) ha p43.frame p43.pc rfl rfl
    (show eval a.preset e.prog 43 s43 = s44 from movZStep _ _ 13 56) ⟨rfl,rfl⟩
  let s45 := (put s44 13 (get s44 13 - get s44 14)).advancePC
  have p45 : At e s45 45 := (p44.write (d := 13) (by decide) _).next
  have w44 := quietStep (i := ⟨44,by decide⟩) ha p44.frame p44.pc rfl rfl
    (show eval a.preset e.prog 44 s44 = s45 from subRegStep ..) ⟨rfl,rfl⟩
  let s46 := (put s45 14 (get s45 10)).advancePC
  have p46 : At e s46 46 := (p45.write (d := 14) (by decide) _).next
  have w45 := quietStep (i := ⟨45,by decide⟩) ha p45.frame p45.pc rfl rfl
    (show eval a.preset e.prog 45 s45 = s46 from regCopy _ _ 14 10) ⟨rfl,rfl⟩
  let s47 := (put s46 14 (get s46 14 <<< ((get s46 13).toNat % 64))).advancePC
  have p47 : At e s47 47 := (p46.write (d := 14) (by decide) _).next
  have w46 := quietStep (i := ⟨46,by decide⟩) ha p46.frame p46.pc rfl rfl
    (show eval a.preset e.prog 46 s46 = s47 from rfl) ⟨rfl,rfl⟩
  let s48 := (put s47 12 (get s47 12 ||| get s47 14)).advancePC
  have p48 : At e s48 48 := (p47.write (d := 12) (by decide) _).next
  have w47 := quietStep (i := ⟨47,by decide⟩) ha p47.frame p47.pc rfl rfl
    (show eval a.preset e.prog 47 s47 = s48 from regOr _ _ 12 14) ⟨rfl,rfl⟩
  let s49 := (put s48 11 (get s48 11 + 1)).advancePC
  have p49 : At e s49 49 := (p48.write (d := 11) (by decide) _).next
  have w48 := quietStep (i := ⟨48,by decide⟩) ha p48.frame p48.pc rfl rfl
    (show eval a.preset e.prog 48 s48 = s49 from increase _ _ 11 1) ⟨rfl,rfl⟩
  let s50 := (put s49 11 (get s49 11 + get s49 11)).advancePC
  have p50 : At e s50 50 := (p49.write (d := 11) (by decide) _).next
  have w49 := quietStep (i := ⟨49,by decide⟩) ha p49.frame p49.pc rfl rfl
    (show eval a.preset e.prog 49 s49 = s50 from addRegStep ..) ⟨rfl,rfl⟩
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w39 w40) w41) w42) w43) w44) w45) w46) w47) w48) w49)
  refine ⟨s50,p50,?_,?_,?_,all⟩
  · unfold key
    rw [← keyEq (indexBound he)]
    simp (config := {decide := true}) only [getPutSame,getPutOther,getNext,s40,s41,s42,s43,s44,s45,s46,s47,s48,s49,s50,hi,hb,ht] <;> rfl
  · rw [← nibbleEq he]
    simp (config := {decide := true}) only [getPutSame,getPutOther,getNext,s40,s41,s42,s43,s44,s45,s46,s47,s48,s49,s50,hi,hb,ht] <;> rfl
  · skip
    simp (config := {decide := true}) only [getPutSame,getPutOther,getNext,s40,s41,s42,s43,s44,s45,s46,s47,s48,s49,s50,hi,hb,ht] <;> rfl

end Lantern.Proofs.ARM64.lantern_trie_key
