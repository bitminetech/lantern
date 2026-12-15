import LanternProofs.ARM64.lantern_trie_hp.Tag

namespace Lantern.Proofs.ARM64.lantern_trie_hp

open Arm64 Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.TrieHp Lantern.Models
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision (Word)

set_option maxRecDepth 4096
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

open Lantern.Proofs.TrieHp

def headerTrace (e : Env) :=
  [quietEvent e 20,
   quietEvent e 21,
   quietEvent e 22,
   quietEvent e 23,
   quietEvent e 24,
   quietEvent e 25,
   quietEvent e 26,
   quietEvent e 27,
   quietEvent e 28,
   quietEvent e 29,
   quietEvent e 30]

theorem doHeader {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {s20 : State}
    (p20 : At e s20 20)
    (hb : get s20 12 = addr (value m a))
    (hu : get s20 13 = pairs (addr (TrieHp.size m a)))
    (ht : get s20 11 = tag (addr (flag m a)) (addr (TrieHp.size m a))) :
    ∃ t, At e t 31 ∧
      get t 12 = addr (value m a) ∧
      get t 13 = pairs (addr (TrieHp.size m a)) ∧
      get t 11 = tag (addr (flag m a)) (addr (TrieHp.size m a)) ∧
      get t 10 = encodedLength (pairs (addr (TrieHp.size m a))) ∧
      get t 14 = lead (pairs (addr (TrieHp.size m a))) ∧
      Fragment e s20 t (headerTrace e) := by
  let s21 := (put s20 10 (0)).advancePC
  have p21 : At e s21 21 := (p20.write (d := 10) (by decide) _).next
  have w20 := quietStep (i := ⟨20,by decide⟩) ha p20.frame p20.pc rfl rfl
    (show eval a.preset e.prog 20 s20 = s21 from movZStep _ _ 10 0) ⟨rfl,rfl⟩
  let s22 := (put s21 10 (get s21 10 - get s21 13)).advancePC
  have p22 : At e s22 22 := (p21.write (d := 10) (by decide) _).next
  have w21 := quietStep (i := ⟨21,by decide⟩) ha p21.frame p21.pc rfl rfl
    (show eval a.preset e.prog 21 s21 = s22 from subRegStep ..) ⟨rfl,rfl⟩
  let s23 := (put s22 10 (get s22 10 >>> 63)).advancePC
  have p23 : At e s23 23 := (p22.write (d := 10) (by decide) _).next
  have w22 := quietStep (i := ⟨22,by decide⟩) ha p22.frame p22.pc rfl rfl
    (show eval a.preset e.prog 22 s22 = s23 from rfl) ⟨rfl,rfl⟩
  let s24 := (put s23 15 (0)).advancePC
  have p24 : At e s24 24 := (p23.write (d := 15) (by decide) _).next
  have w23 := quietStep (i := ⟨23,by decide⟩) ha p23.frame p23.pc rfl rfl
    (show eval a.preset e.prog 23 s23 = s24 from movZStep _ _ 15 0) ⟨rfl,rfl⟩
  let s25 := (put s24 15 (get s24 15 - get s24 10)).advancePC
  have p25 : At e s25 25 := (p24.write (d := 15) (by decide) _).next
  have w24 := quietStep (i := ⟨24,by decide⟩) ha p24.frame p24.pc rfl rfl
    (show eval a.preset e.prog 24 s24 = s25 from subRegStep ..) ⟨rfl,rfl⟩
  let s26 := (put s25 14 (get s25 13)).advancePC
  have p26 : At e s26 26 := (p25.write (d := 14) (by decide) _).next
  have w25 := quietStep (i := ⟨25,by decide⟩) ha p25.frame p25.pc rfl rfl
    (show eval a.preset e.prog 25 s25 = s26 from regCopy _ _ 14 13) ⟨rfl,rfl⟩
  let s27 := (put s26 14 (get s26 14 + 1)).advancePC
  have p27 : At e s27 27 := (p26.write (d := 14) (by decide) _).next
  have w26 := quietStep (i := ⟨26,by decide⟩) ha p26.frame p26.pc rfl rfl
    (show eval a.preset e.prog 26 s26 = s27 from increase _ _ 14 1) ⟨rfl,rfl⟩
  let s28 := (put s27 10 (get s27 10 + get s27 14)).advancePC
  have p28 : At e s28 28 := (p27.write (d := 10) (by decide) _).next
  have w27 := quietStep (i := ⟨27,by decide⟩) ha p27.frame p27.pc rfl rfl
    (show eval a.preset e.prog 27 s27 = s28 from addRegStep ..) ⟨rfl,rfl⟩
  let s29 := (put s28 14 (get s28 14 + 127)).advancePC
  have p29 : At e s29 29 := (p28.write (d := 14) (by decide) _).next
  have w28 := quietStep (i := ⟨28,by decide⟩) ha p28.frame p28.pc rfl rfl
    (show eval a.preset e.prog 28 s28 = s29 from increase _ _ 14 127) ⟨rfl,rfl⟩
  let s30 := (put s29 14 (get s29 14 + 1)).advancePC
  have p30 : At e s30 30 := (p29.write (d := 14) (by decide) _).next
  have w29 := quietStep (i := ⟨29,by decide⟩) ha p29.frame p29.pc rfl rfl
    (show eval a.preset e.prog 29 s29 = s30 from increase _ _ 14 1) ⟨rfl,rfl⟩
  let s31 := (put s30 14 (get s30 14 &&& get s30 15)).advancePC
  have p31 : At e s31 31 := (p30.write (d := 14) (by decide) _).next
  have w30 := quietStep (i := ⟨30,by decide⟩) ha p30.frame p30.pc rfl rfl
    (show eval a.preset e.prog 30 s30 = s31 from regAnd _ _ 14 15) ⟨rfl,rfl⟩
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w20 w21) w22) w23) w24) w25) w26) w27) w28) w29) w30)
  refine ⟨s31,p31,?_,?_,?_,?_,?_,all⟩
  · skip
    simp (config := {decide := true}) only [getPutSame,getPutOther,getNext,s21,s22,s23,s24,s25,s26,s27,s28,s29,s30,s31,hb,hu,ht] <;> rfl
  · skip
    simp (config := {decide := true}) only [getPutSame,getPutOther,getNext,s21,s22,s23,s24,s25,s26,s27,s28,s29,s30,s31,hb,hu,ht] <;> rfl
  · skip
    simp (config := {decide := true}) only [getPutSame,getPutOther,getNext,s21,s22,s23,s24,s25,s26,s27,s28,s29,s30,s31,hb,hu,ht] <;> rfl
  · skip
    simp (config := {decide := true}) only [getPutSame,getPutOther,getNext,s21,s22,s23,s24,s25,s26,s27,s28,s29,s30,s31,hb,hu,ht] <;> rfl
  · skip
    simp (config := {decide := true}) only [getPutSame,getPutOther,getNext,s21,s22,s23,s24,s25,s26,s27,s28,s29,s30,s31,hb,hu,ht] <;> rfl

end Lantern.Proofs.ARM64.lantern_trie_hp
