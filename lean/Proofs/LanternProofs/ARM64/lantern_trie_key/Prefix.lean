import LanternProofs.ARM64.lantern_trie_key.Rotate

namespace Lantern.Proofs.ARM64.lantern_trie_key

open Arm64 Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.TrieKey Lantern.Models
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision (Word)

set_option maxRecDepth 4096
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

open Lantern.Proofs.TrieKey

def prefixTrace (e : Env) :=
  [quietEvent e 14,
   quietEvent e 15,
   quietEvent e 16,
   quietEvent e 17,
   quietEvent e 18,
   quietEvent e 19,
   quietEvent e 20,
   quietEvent e 21,
   quietEvent e 22,
   quietEvent e 23]

theorem doPrefix {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {s14 : State}
    (p14 : At e s14 14)
    (hi : get s14 10 = addr (index m a)) :
    ∃ t, At e t 24 ∧
      get t 10 = addr (index m a) ∧
      get t 12 = start (addr (index m a)) ∧
      get t 11 = high (addr (index m a)) + 3 ∧
      Fragment e s14 t (prefixTrace e) := by
  let s15 := (put s14 12 (127)).advancePC
  have p15 : At e s15 15 := (p14.write (d := 12) (by decide) _).next
  have w14 := quietStep (i := ⟨14,by decide⟩) ha p14.frame p14.pc rfl rfl
    (show eval a.preset e.prog 14 s14 = s15 from movZStep _ _ 12 127) ⟨rfl,rfl⟩
  let s16 := (put s15 12 (get s15 12 - get s15 10)).advancePC
  have p16 : At e s16 16 := (p15.write (d := 12) (by decide) _).next
  have w15 := quietStep (i := ⟨15,by decide⟩) ha p15.frame p15.pc rfl rfl
    (show eval a.preset e.prog 15 s15 = s16 from subRegStep ..) ⟨rfl,rfl⟩
  let s17 := (put s16 12 (get s16 12 >>> 63)).advancePC
  have p17 : At e s17 17 := (p16.write (d := 12) (by decide) _).next
  have w16 := quietStep (i := ⟨16,by decide⟩) ha p16.frame p16.pc rfl rfl
    (show eval a.preset e.prog 16 s16 = s17 from rfl) ⟨rfl,rfl⟩
  let s18 := (put s17 11 (get s17 12)).advancePC
  have p18 : At e s18 18 := (p17.write (d := 11) (by decide) _).next
  have w17 := quietStep (i := ⟨17,by decide⟩) ha p17.frame p17.pc rfl rfl
    (show eval a.preset e.prog 17 s17 = s18 from regCopy _ _ 11 12) ⟨rfl,rfl⟩
  let s19 := (put s18 11 (get s18 11 + 3)).advancePC
  have p19 : At e s19 19 := (p18.write (d := 11) (by decide) _).next
  have w18 := quietStep (i := ⟨18,by decide⟩) ha p18.frame p18.pc rfl rfl
    (show eval a.preset e.prog 18 s18 = s19 from increase _ _ 11 3) ⟨rfl,rfl⟩
  let s20 := (put s19 14 (get s19 10)).advancePC
  have p20 : At e s20 20 := (p19.write (d := 14) (by decide) _).next
  have w19 := quietStep (i := ⟨19,by decide⟩) ha p19.frame p19.pc rfl rfl
    (show eval a.preset e.prog 19 s19 = s20 from regCopy _ _ 14 10) ⟨rfl,rfl⟩
  let s21 := (put s20 14 (get s20 14 - 1)).advancePC
  have p21 : At e s21 21 := (p20.write (d := 14) (by decide) _).next
  have w20 := quietStep (i := ⟨20,by decide⟩) ha p20.frame p20.pc rfl rfl
    (show eval a.preset e.prog 20 s20 = s21 from decrease _ _ 14) ⟨rfl,rfl⟩
  let s22 := (put s21 14 (get s21 14 >>> 63)).advancePC
  have p22 : At e s22 22 := (p21.write (d := 14) (by decide) _).next
  have w21 := quietStep (i := ⟨21,by decide⟩) ha p21.frame p21.pc rfl rfl
    (show eval a.preset e.prog 21 s21 = s22 from rfl) ⟨rfl,rfl⟩
  let s23 := (put s22 12 (get s22 12 + get s22 14)).advancePC
  have p23 : At e s23 23 := (p22.write (d := 12) (by decide) _).next
  have w22 := quietStep (i := ⟨22,by decide⟩) ha p22.frame p22.pc rfl rfl
    (show eval a.preset e.prog 22 s22 = s23 from addRegStep ..) ⟨rfl,rfl⟩
  let s24 := (put s23 12 (get s23 12 <<< 7)).advancePC
  have p24 : At e s24 24 := (p23.write (d := 12) (by decide) _).next
  have w23 := quietStep (i := ⟨23,by decide⟩) ha p23.frame p23.pc rfl rfl
    (show eval a.preset e.prog 23 s23 = s24 from rfl) ⟨rfl,rfl⟩
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w14 w15) w16) w17) w18) w19) w20) w21) w22) w23)
  refine ⟨s24,p24,?_,?_,?_,all⟩
  · skip
    simp (config := {decide := true}) only [getPutSame,getPutOther,getNext,s15,s16,s17,s18,s19,s20,s21,s22,s23,s24,hi] <;> rfl
  · skip
    simp (config := {decide := true}) only [getPutSame,getPutOther,getNext,s15,s16,s17,s18,s19,s20,s21,s22,s23,s24,hi] <;> rfl
  · skip
    simp (config := {decide := true}) only [getPutSame,getPutOther,getNext,s15,s16,s17,s18,s19,s20,s21,s22,s23,s24,hi] <;> rfl

end Lantern.Proofs.ARM64.lantern_trie_key
