import LanternProofs.ARM64.lantern_trie_hp.Slice

namespace Lantern.Proofs.ARM64.lantern_trie_hp

open Arm64 Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.TrieHp Lantern.Models
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision (Word)

set_option maxRecDepth 4096
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

open Lantern.Proofs.TrieHp

def tagTrace (e : Env) :=
  [quietEvent e 14,
   quietEvent e 15,
   quietEvent e 16,
   quietEvent e 17,
   quietEvent e 18,
   quietEvent e 19]

theorem doTag {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {s14 : State}
    (p14 : At e s14 14)
    (hi : get s14 10 = addr (TrieHp.size m a))
    (ht : get s14 11 = addr (flag m a))
    (hb : get s14 12 = addr (value m a)) :
    ∃ t, At e t 20 ∧
      get t 12 = addr (value m a) ∧
      get t 13 = pairs (addr (TrieHp.size m a)) ∧
      get t 11 = tag (addr (flag m a)) (addr (TrieHp.size m a)) ∧
      Fragment e s14 t (tagTrace e) := by
  let s15 := (put s14 13 (get s14 10)).advancePC
  have p15 : At e s15 15 := (p14.write (d := 13) (by decide) _).next
  have w14 := quietStep (i := ⟨14,by decide⟩) ha p14.frame p14.pc rfl rfl
    (show eval a.preset e.prog 14 s14 = s15 from regCopy _ _ 13 10) ⟨rfl,rfl⟩
  let s16 := (put s15 13 (get s15 13 >>> 1)).advancePC
  have p16 : At e s16 16 := (p15.write (d := 13) (by decide) _).next
  have w15 := quietStep (i := ⟨15,by decide⟩) ha p15.frame p15.pc rfl rfl
    (show eval a.preset e.prog 15 s15 = s16 from rfl) ⟨rfl,rfl⟩
  let s17 := (put s16 10 (get s16 10 - get s16 13)).advancePC
  have p17 : At e s17 17 := (p16.write (d := 10) (by decide) _).next
  have w16 := quietStep (i := ⟨16,by decide⟩) ha p16.frame p16.pc rfl rfl
    (show eval a.preset e.prog 16 s16 = s17 from subRegStep ..) ⟨rfl,rfl⟩
  let s18 := (put s17 10 (get s17 10 - get s17 13)).advancePC
  have p18 : At e s18 18 := (p17.write (d := 10) (by decide) _).next
  have w17 := quietStep (i := ⟨17,by decide⟩) ha p17.frame p17.pc rfl rfl
    (show eval a.preset e.prog 17 s17 = s18 from subRegStep ..) ⟨rfl,rfl⟩
  let s19 := (put s18 11 (get s18 11 + get s18 10)).advancePC
  have p19 : At e s19 19 := (p18.write (d := 11) (by decide) _).next
  have w18 := quietStep (i := ⟨18,by decide⟩) ha p18.frame p18.pc rfl rfl
    (show eval a.preset e.prog 18 s18 = s19 from addRegStep ..) ⟨rfl,rfl⟩
  let s20 := (put s19 11 (get s19 11 <<< 4)).advancePC
  have p20 : At e s20 20 := (p19.write (d := 11) (by decide) _).next
  have w19 := quietStep (i := ⟨19,by decide⟩) ha p19.frame p19.pc rfl rfl
    (show eval a.preset e.prog 19 s19 = s20 from rfl) ⟨rfl,rfl⟩
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w14 w15) w16) w17) w18) w19)
  refine ⟨s20,p20,?_,?_,?_,all⟩
  · skip
    simp (config := {decide := true}) only [getPutSame,getPutOther,getNext,s15,s16,s17,s18,s19,s20,hi,ht,hb] <;> rfl
  · skip
    simp (config := {decide := true}) only [getPutSame,getPutOther,getNext,s15,s16,s17,s18,s19,s20,hi,ht,hb] <;> rfl
  · skip
    simp (config := {decide := true}) only [getPutSame,getPutOther,getNext,s15,s16,s17,s18,s19,s20,hi,ht,hb] <;> rfl

end Lantern.Proofs.ARM64.lantern_trie_hp
