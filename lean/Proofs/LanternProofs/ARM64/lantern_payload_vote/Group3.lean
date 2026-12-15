import LanternProofs.ARM64.lantern_payload_vote.Read3

namespace Lantern.Proofs.ARM64.lantern_payload_vote

open Arm64 Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.PayloadVote Lantern.Models
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision (Word)

set_option maxRecDepth 4096
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

open Lantern.Proofs.PayloadVote

set_option maxHeartbeats 5000000

def group3Trace (e : Env) (a : Args) :=
  [quietEvent e 95,
   quietEvent e 96,
   readEvent e 97 (a.view+0),
   quietEvent e 98,
   quietEvent e 99,
   quietEvent e 100,
   quietEvent e 101,
   quietEvent e 102,
   readEvent e 103 (a.view+8),
   quietEvent e 104,
   quietEvent e 105,
   quietEvent e 106]

theorem doGroup3 {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) {s95 : State}
    (p95 : At e s95 95)
    (hb : get s95 12 = matching m a 3)
    (hi : get s95 10 = accumulate m a 3) :
    ∃ t, At e t 107 ∧
      get t 12 = nibbles (matching m a 3) ∧
      get t 10 = accumulate m a 3 ∧
      Fragment e s95 t (group3Trace e a) := by
  let s96 := (put s95 13 (get s95 12)).advancePC
  have p96 : At e s96 96 := (p95.write (d := 13) (by decide) _).next
  have w95 := quietStep (i := ⟨95,by decide⟩) ha p95.frame p95.pc rfl rfl
    (show eval a.preset e.prog 95 s95 = s96 from regCopy _ _ 13 12) ⟨rfl,rfl⟩
  let s97 := (put s96 13 (get s96 13 >>> 1)).advancePC
  have p97 : At e s97 97 := (p96.write (d := 13) (by decide) _).next
  have w96 := quietStep (i := ⟨96,by decide⟩) ha p96.frame p96.pc rfl rfl
    (show eval a.preset e.prog 96 s96 = s97 from rfl) ⟨rfl,rfl⟩
  let s98 := (put s97 15 (addr (u64At m (a.view+0)))).advancePC
  have p98 : At e s98 98 := (p97.write (d := 15) (by decide) _).next
  have w97 := readWordStep (i := ⟨97,by decide⟩) ha p97 (reg := 15) (off := 0) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s99 := (put s98 13 (get s98 13 &&& get s98 15)).advancePC
  have p99 : At e s99 99 := (p98.write (d := 13) (by decide) _).next
  have w98 := quietStep (i := ⟨98,by decide⟩) ha p98.frame p98.pc rfl rfl
    (show eval a.preset e.prog 98 s98 = s99 from regAnd _ _ 13 15) ⟨rfl,rfl⟩
  let s100 := (put s99 12 (get s99 12 &&& get s99 15)).advancePC
  have p100 : At e s100 100 := (p99.write (d := 12) (by decide) _).next
  have w99 := quietStep (i := ⟨99,by decide⟩) ha p99.frame p99.pc rfl rfl
    (show eval a.preset e.prog 99 s99 = s100 from regAnd _ _ 12 15) ⟨rfl,rfl⟩
  let s101 := (put s100 12 (get s100 12 + get s100 13)).advancePC
  have p101 : At e s101 101 := (p100.write (d := 12) (by decide) _).next
  have w100 := quietStep (i := ⟨100,by decide⟩) ha p100.frame p100.pc rfl rfl
    (show eval a.preset e.prog 100 s100 = s101 from addRegStep ..) ⟨rfl,rfl⟩
  let s102 := (put s101 13 (get s101 12)).advancePC
  have p102 : At e s102 102 := (p101.write (d := 13) (by decide) _).next
  have w101 := quietStep (i := ⟨101,by decide⟩) ha p101.frame p101.pc rfl rfl
    (show eval a.preset e.prog 101 s101 = s102 from regCopy _ _ 13 12) ⟨rfl,rfl⟩
  let s103 := (put s102 13 (get s102 13 >>> 2)).advancePC
  have p103 : At e s103 103 := (p102.write (d := 13) (by decide) _).next
  have w102 := quietStep (i := ⟨102,by decide⟩) ha p102.frame p102.pc rfl rfl
    (show eval a.preset e.prog 102 s102 = s103 from rfl) ⟨rfl,rfl⟩
  let s104 := (put s103 15 (addr (u64At m (a.view+8)))).advancePC
  have p104 : At e s104 104 := (p103.write (d := 15) (by decide) _).next
  have w103 := readWordStep (i := ⟨103,by decide⟩) ha p103 (reg := 15) (off := 8) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s105 := (put s104 13 (get s104 13 &&& get s104 15)).advancePC
  have p105 : At e s105 105 := (p104.write (d := 13) (by decide) _).next
  have w104 := quietStep (i := ⟨104,by decide⟩) ha p104.frame p104.pc rfl rfl
    (show eval a.preset e.prog 104 s104 = s105 from regAnd _ _ 13 15) ⟨rfl,rfl⟩
  let s106 := (put s105 12 (get s105 12 &&& get s105 15)).advancePC
  have p106 : At e s106 106 := (p105.write (d := 12) (by decide) _).next
  have w105 := quietStep (i := ⟨105,by decide⟩) ha p105.frame p105.pc rfl rfl
    (show eval a.preset e.prog 105 s105 = s106 from regAnd _ _ 12 15) ⟨rfl,rfl⟩
  let s107 := (put s106 12 (get s106 12 + get s106 13)).advancePC
  have p107 : At e s107 107 := (p106.write (d := 12) (by decide) _).next
  have w106 := quietStep (i := ⟨106,by decide⟩) ha p106.frame p106.pc rfl rfl
    (show eval a.preset e.prog 106 s106 = s107 from addRegStep ..) ⟨rfl,rfl⟩
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w95 w96) w97) w98) w99) w100) w101) w102) w103) w104) w105) w106)
  refine ⟨s107,p107,?_,?_,all⟩
  · skip
    have m1 := he.mask1
    rw [field,SeenSize.ethRead_eq] at m1
    have m2 := he.mask2
    rw [field,SeenSize.ethRead_eq] at m2
    simp (config := {decide := true}) only [getPutSame,getPutOther,getNext,s96,s97,s98,s99,s100,s101,s102,s103,s104,s105,s106,s107,hb,hi,Lantern.Reference.PayloadVote.word,field,SeenSize.ethRead_eq,u64At,nibbles,pairs,merge,mask1,mask2,m1,m2] <;> rfl
  · skip
    have m1 := he.mask1
    rw [field,SeenSize.ethRead_eq] at m1
    have m2 := he.mask2
    rw [field,SeenSize.ethRead_eq] at m2
    simp (config := {decide := true}) only [getPutSame,getPutOther,getNext,s96,s97,s98,s99,s100,s101,s102,s103,s104,s105,s106,s107,hb,hi,Lantern.Reference.PayloadVote.word,field,SeenSize.ethRead_eq,u64At,nibbles,pairs,merge,mask1,mask2,m1,m2] <;> rfl

end Lantern.Proofs.ARM64.lantern_payload_vote
