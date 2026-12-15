import LanternProofs.ARM64.lantern_trie_key.Prefix

namespace Lantern.Proofs.ARM64.lantern_trie_key

open Arm64 Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.TrieKey Lantern.Models
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision (Word)

set_option maxRecDepth 4096
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

open Lantern.Proofs.TrieKey

def widthTrace (e : Env) :=
  [quietEvent e 24,
   quietEvent e 25,
   quietEvent e 26,
   quietEvent e 27,
   quietEvent e 28,
   quietEvent e 29,
   quietEvent e 30,
   quietEvent e 31,
   quietEvent e 32,
   quietEvent e 33,
   quietEvent e 34,
   quietEvent e 35,
   quietEvent e 36,
   quietEvent e 37,
   quietEvent e 38]

theorem doWidth {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {s24 : State}
    (p24 : At e s24 24)
    (hi : get s24 10 = addr (index m a))
    (hb : get s24 12 = start (addr (index m a)))
    (ht : get s24 11 = high (addr (index m a)) + 3) :
    ∃ t, At e t 39 ∧
      get t 10 = addr (index m a) ∧
      get t 12 = start (addr (index m a)) ∧
      get t 11 = count (addr (index m a)) ∧
      Fragment e s24 t (widthTrace e) := by
  let s25 := (put s24 14 (get s24 10)).advancePC
  have p25 : At e s25 25 := (p24.write (d := 14) (by decide) _).next
  have w24 := quietStep (i := ⟨24,by decide⟩) ha p24.frame p24.pc rfl rfl
    (show eval a.preset e.prog 24 s24 = s25 from regCopy _ _ 14 10) ⟨rfl,rfl⟩
  let s26 := (put s25 14 (get s25 14 >>> 8)).advancePC
  have p26 : At e s26 26 := (p25.write (d := 14) (by decide) _).next
  have w25 := quietStep (i := ⟨25,by decide⟩) ha p25.frame p25.pc rfl rfl
    (show eval a.preset e.prog 25 s25 = s26 from rfl) ⟨rfl,rfl⟩
  let s27 := (put s26 14 (get s26 14 - 1)).advancePC
  have p27 : At e s27 27 := (p26.write (d := 14) (by decide) _).next
  have w26 := quietStep (i := ⟨26,by decide⟩) ha p26.frame p26.pc rfl rfl
    (show eval a.preset e.prog 26 s26 = s27 from decrease _ _ 14) ⟨rfl,rfl⟩
  let s28 := (put s27 14 (get s27 14 >>> 63)).advancePC
  have p28 : At e s28 28 := (p27.write (d := 14) (by decide) _).next
  have w27 := quietStep (i := ⟨27,by decide⟩) ha p27.frame p27.pc rfl rfl
    (show eval a.preset e.prog 27 s27 = s28 from rfl) ⟨rfl,rfl⟩
  let s29 := (put s28 11 (get s28 11 - get s28 14)).advancePC
  have p29 : At e s29 29 := (p28.write (d := 11) (by decide) _).next
  have w28 := quietStep (i := ⟨28,by decide⟩) ha p28.frame p28.pc rfl rfl
    (show eval a.preset e.prog 28 s28 = s29 from subRegStep ..) ⟨rfl,rfl⟩
  let s30 := (put s29 14 (get s29 10)).advancePC
  have p30 : At e s30 30 := (p29.write (d := 14) (by decide) _).next
  have w29 := quietStep (i := ⟨29,by decide⟩) ha p29.frame p29.pc rfl rfl
    (show eval a.preset e.prog 29 s29 = s30 from regCopy _ _ 14 10) ⟨rfl,rfl⟩
  let s31 := (put s30 14 (get s30 14 >>> 16)).advancePC
  have p31 : At e s31 31 := (p30.write (d := 14) (by decide) _).next
  have w30 := quietStep (i := ⟨30,by decide⟩) ha p30.frame p30.pc rfl rfl
    (show eval a.preset e.prog 30 s30 = s31 from rfl) ⟨rfl,rfl⟩
  let s32 := (put s31 14 (get s31 14 - 1)).advancePC
  have p32 : At e s32 32 := (p31.write (d := 14) (by decide) _).next
  have w31 := quietStep (i := ⟨31,by decide⟩) ha p31.frame p31.pc rfl rfl
    (show eval a.preset e.prog 31 s31 = s32 from decrease _ _ 14) ⟨rfl,rfl⟩
  let s33 := (put s32 14 (get s32 14 >>> 63)).advancePC
  have p33 : At e s33 33 := (p32.write (d := 14) (by decide) _).next
  have w32 := quietStep (i := ⟨32,by decide⟩) ha p32.frame p32.pc rfl rfl
    (show eval a.preset e.prog 32 s32 = s33 from rfl) ⟨rfl,rfl⟩
  let s34 := (put s33 11 (get s33 11 - get s33 14)).advancePC
  have p34 : At e s34 34 := (p33.write (d := 11) (by decide) _).next
  have w33 := quietStep (i := ⟨33,by decide⟩) ha p33.frame p33.pc rfl rfl
    (show eval a.preset e.prog 33 s33 = s34 from subRegStep ..) ⟨rfl,rfl⟩
  let s35 := (put s34 14 (get s34 10)).advancePC
  have p35 : At e s35 35 := (p34.write (d := 14) (by decide) _).next
  have w34 := quietStep (i := ⟨34,by decide⟩) ha p34.frame p34.pc rfl rfl
    (show eval a.preset e.prog 34 s34 = s35 from regCopy _ _ 14 10) ⟨rfl,rfl⟩
  let s36 := (put s35 14 (get s35 14 >>> 24)).advancePC
  have p36 : At e s36 36 := (p35.write (d := 14) (by decide) _).next
  have w35 := quietStep (i := ⟨35,by decide⟩) ha p35.frame p35.pc rfl rfl
    (show eval a.preset e.prog 35 s35 = s36 from rfl) ⟨rfl,rfl⟩
  let s37 := (put s36 14 (get s36 14 - 1)).advancePC
  have p37 : At e s37 37 := (p36.write (d := 14) (by decide) _).next
  have w36 := quietStep (i := ⟨36,by decide⟩) ha p36.frame p36.pc rfl rfl
    (show eval a.preset e.prog 36 s36 = s37 from decrease _ _ 14) ⟨rfl,rfl⟩
  let s38 := (put s37 14 (get s37 14 >>> 63)).advancePC
  have p38 : At e s38 38 := (p37.write (d := 14) (by decide) _).next
  have w37 := quietStep (i := ⟨37,by decide⟩) ha p37.frame p37.pc rfl rfl
    (show eval a.preset e.prog 37 s37 = s38 from rfl) ⟨rfl,rfl⟩
  let s39 := (put s38 11 (get s38 11 - get s38 14)).advancePC
  have p39 : At e s39 39 := (p38.write (d := 11) (by decide) _).next
  have w38 := quietStep (i := ⟨38,by decide⟩) ha p38.frame p38.pc rfl rfl
    (show eval a.preset e.prog 38 s38 = s39 from subRegStep ..) ⟨rfl,rfl⟩
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w24 w25) w26) w27) w28) w29) w30) w31) w32) w33) w34) w35) w36) w37) w38)
  refine ⟨s39,p39,?_,?_,?_,all⟩
  · skip
    simp (config := {decide := true}) only [getPutSame,getPutOther,getNext,s25,s26,s27,s28,s29,s30,s31,s32,s33,s34,s35,s36,s37,s38,s39,hi,hb,ht] <;> rfl
  · skip
    simp (config := {decide := true}) only [getPutSame,getPutOther,getNext,s25,s26,s27,s28,s29,s30,s31,s32,s33,s34,s35,s36,s37,s38,s39,hi,hb,ht] <;> rfl
  · skip
    simp (config := {decide := true}) only [getPutSame,getPutOther,getNext,s25,s26,s27,s28,s29,s30,s31,s32,s33,s34,s35,s36,s37,s38,s39,hi,hb,ht] <;> rfl

end Lantern.Proofs.ARM64.lantern_trie_key
