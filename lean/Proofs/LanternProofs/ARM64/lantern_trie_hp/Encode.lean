import LanternProofs.ARM64.lantern_trie_hp.Header

namespace Lantern.Proofs.ARM64.lantern_trie_hp

open Arm64 Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.TrieHp Lantern.Models
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision (Word)

set_option maxRecDepth 4096
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

open Lantern.Proofs.TrieHp

def encodeTrace (e : Env) :=
  [quietEvent e 31,
   quietEvent e 32,
   quietEvent e 33,
   quietEvent e 34,
   quietEvent e 35,
   quietEvent e 36]

theorem doEncode {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) {s31 : State}
    (p31 : At e s31 31)
    (hb : get s31 12 = addr (value m a))
    (hu : get s31 13 = pairs (addr (TrieHp.size m a)))
    (ht : get s31 11 = tag (addr (flag m a)) (addr (TrieHp.size m a)))
    (hi : get s31 10 = encodedLength (pairs (addr (TrieHp.size m a))))
    (hv : get s31 14 = lead (pairs (addr (TrieHp.size m a)))) :
    ∃ t, At e t 37 ∧
      get t 12 = addr (resultWord m a) ∧
      get t 11 = addr (resultSize m a) ∧
      Fragment e s31 t (encodeTrace e) := by
  let s32 := (put s31 14 (get s31 14 <<< 8)).advancePC
  have p32 : At e s32 32 := (p31.write (d := 14) (by decide) _).next
  have w31 := quietStep (i := ⟨31,by decide⟩) ha p31.frame p31.pc rfl rfl
    (show eval a.preset e.prog 31 s31 = s32 from rfl) ⟨rfl,rfl⟩
  let s33 := (put s32 14 (get s32 14 + get s32 11)).advancePC
  have p33 : At e s33 33 := (p32.write (d := 14) (by decide) _).next
  have w32 := quietStep (i := ⟨32,by decide⟩) ha p32.frame p32.pc rfl rfl
    (show eval a.preset e.prog 32 s32 = s33 from addRegStep ..) ⟨rfl,rfl⟩
  let s34 := (put s33 13 (get s33 13 <<< 3)).advancePC
  have p34 : At e s34 34 := (p33.write (d := 13) (by decide) _).next
  have w33 := quietStep (i := ⟨33,by decide⟩) ha p33.frame p33.pc rfl rfl
    (show eval a.preset e.prog 33 s33 = s34 from rfl) ⟨rfl,rfl⟩
  let s35 := (put s34 14 (get s34 14 <<< ((get s34 13).toNat % 64))).advancePC
  have p35 : At e s35 35 := (p34.write (d := 14) (by decide) _).next
  have w34 := quietStep (i := ⟨34,by decide⟩) ha p34.frame p34.pc rfl rfl
    (show eval a.preset e.prog 34 s34 = s35 from rfl) ⟨rfl,rfl⟩
  let s36 := (put s35 12 (get s35 12 + get s35 14)).advancePC
  have p36 : At e s36 36 := (p35.write (d := 12) (by decide) _).next
  have w35 := quietStep (i := ⟨35,by decide⟩) ha p35.frame p35.pc rfl rfl
    (show eval a.preset e.prog 35 s35 = s36 from addRegStep ..) ⟨rfl,rfl⟩
  let s37 := (put s36 11 (get s36 10)).advancePC
  have p37 : At e s37 37 := (p36.write (d := 11) (by decide) _).next
  have w36 := quietStep (i := ⟨36,by decide⟩) ha p36.frame p36.pc rfl rfl
    (show eval a.preset e.prog 36 s36 = s37 from regCopy _ _ 11 10) ⟨rfl,rfl⟩
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w31 w32) w33) w34) w35) w36)
  refine ⟨s37,p37,?_,?_,all⟩
  · rw [← wordEq he]
    simp (config := {decide := true}) only [getPutSame,getPutOther,getNext,s32,s33,s34,s35,s36,s37,hb,hu,ht,hi,hv] <;> rfl
  · rw [← lengthEq he]
    simp (config := {decide := true}) only [getPutSame,getPutOther,getNext,s32,s33,s34,s35,s36,s37,hb,hu,ht,hi,hv] <;> rfl

end Lantern.Proofs.ARM64.lantern_trie_hp
