import LanternProofs.ARM64.lantern_payload_vote.Read2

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

def group2Trace (e : Env) (a : Args) :=
  [quietEvent e 65,
   quietEvent e 66,
   readEvent e 67 (a.view+0),
   quietEvent e 68,
   quietEvent e 69,
   quietEvent e 70,
   quietEvent e 71,
   quietEvent e 72,
   readEvent e 73 (a.view+8),
   quietEvent e 74,
   quietEvent e 75,
   quietEvent e 76]

theorem doGroup2 {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) {s65 : State}
    (p65 : At e s65 65)
    (hb : get s65 12 = matching m a 2)
    (hi : get s65 10 = accumulate m a 2) :
    ∃ t, At e t 77 ∧
      get t 12 = nibbles (matching m a 2) ∧
      get t 10 = accumulate m a 2 ∧
      Fragment e s65 t (group2Trace e a) := by
  let s66 := (put s65 13 (get s65 12)).advancePC
  have p66 : At e s66 66 := (p65.write (d := 13) (by decide) _).next
  have w65 := quietStep (i := ⟨65,by decide⟩) ha p65.frame p65.pc rfl rfl
    (show eval a.preset e.prog 65 s65 = s66 from regCopy _ _ 13 12) ⟨rfl,rfl⟩
  let s67 := (put s66 13 (get s66 13 >>> 1)).advancePC
  have p67 : At e s67 67 := (p66.write (d := 13) (by decide) _).next
  have w66 := quietStep (i := ⟨66,by decide⟩) ha p66.frame p66.pc rfl rfl
    (show eval a.preset e.prog 66 s66 = s67 from rfl) ⟨rfl,rfl⟩
  let s68 := (put s67 15 (addr (u64At m (a.view+0)))).advancePC
  have p68 : At e s68 68 := (p67.write (d := 15) (by decide) _).next
  have w67 := readWordStep (i := ⟨67,by decide⟩) ha p67 (reg := 15) (off := 0) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s69 := (put s68 13 (get s68 13 &&& get s68 15)).advancePC
  have p69 : At e s69 69 := (p68.write (d := 13) (by decide) _).next
  have w68 := quietStep (i := ⟨68,by decide⟩) ha p68.frame p68.pc rfl rfl
    (show eval a.preset e.prog 68 s68 = s69 from regAnd _ _ 13 15) ⟨rfl,rfl⟩
  let s70 := (put s69 12 (get s69 12 &&& get s69 15)).advancePC
  have p70 : At e s70 70 := (p69.write (d := 12) (by decide) _).next
  have w69 := quietStep (i := ⟨69,by decide⟩) ha p69.frame p69.pc rfl rfl
    (show eval a.preset e.prog 69 s69 = s70 from regAnd _ _ 12 15) ⟨rfl,rfl⟩
  let s71 := (put s70 12 (get s70 12 + get s70 13)).advancePC
  have p71 : At e s71 71 := (p70.write (d := 12) (by decide) _).next
  have w70 := quietStep (i := ⟨70,by decide⟩) ha p70.frame p70.pc rfl rfl
    (show eval a.preset e.prog 70 s70 = s71 from addRegStep ..) ⟨rfl,rfl⟩
  let s72 := (put s71 13 (get s71 12)).advancePC
  have p72 : At e s72 72 := (p71.write (d := 13) (by decide) _).next
  have w71 := quietStep (i := ⟨71,by decide⟩) ha p71.frame p71.pc rfl rfl
    (show eval a.preset e.prog 71 s71 = s72 from regCopy _ _ 13 12) ⟨rfl,rfl⟩
  let s73 := (put s72 13 (get s72 13 >>> 2)).advancePC
  have p73 : At e s73 73 := (p72.write (d := 13) (by decide) _).next
  have w72 := quietStep (i := ⟨72,by decide⟩) ha p72.frame p72.pc rfl rfl
    (show eval a.preset e.prog 72 s72 = s73 from rfl) ⟨rfl,rfl⟩
  let s74 := (put s73 15 (addr (u64At m (a.view+8)))).advancePC
  have p74 : At e s74 74 := (p73.write (d := 15) (by decide) _).next
  have w73 := readWordStep (i := ⟨73,by decide⟩) ha p73 (reg := 15) (off := 8) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s75 := (put s74 13 (get s74 13 &&& get s74 15)).advancePC
  have p75 : At e s75 75 := (p74.write (d := 13) (by decide) _).next
  have w74 := quietStep (i := ⟨74,by decide⟩) ha p74.frame p74.pc rfl rfl
    (show eval a.preset e.prog 74 s74 = s75 from regAnd _ _ 13 15) ⟨rfl,rfl⟩
  let s76 := (put s75 12 (get s75 12 &&& get s75 15)).advancePC
  have p76 : At e s76 76 := (p75.write (d := 12) (by decide) _).next
  have w75 := quietStep (i := ⟨75,by decide⟩) ha p75.frame p75.pc rfl rfl
    (show eval a.preset e.prog 75 s75 = s76 from regAnd _ _ 12 15) ⟨rfl,rfl⟩
  let s77 := (put s76 12 (get s76 12 + get s76 13)).advancePC
  have p77 : At e s77 77 := (p76.write (d := 12) (by decide) _).next
  have w76 := quietStep (i := ⟨76,by decide⟩) ha p76.frame p76.pc rfl rfl
    (show eval a.preset e.prog 76 s76 = s77 from addRegStep ..) ⟨rfl,rfl⟩
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w65 w66) w67) w68) w69) w70) w71) w72) w73) w74) w75) w76)
  refine ⟨s77,p77,?_,?_,all⟩
  · skip
    have m1 := he.mask1
    rw [field,SeenSize.ethRead_eq] at m1
    have m2 := he.mask2
    rw [field,SeenSize.ethRead_eq] at m2
    simp (config := {decide := true}) only [getPutSame,getPutOther,getNext,s66,s67,s68,s69,s70,s71,s72,s73,s74,s75,s76,s77,hb,hi,Lantern.Reference.PayloadVote.word,field,SeenSize.ethRead_eq,u64At,nibbles,pairs,merge,mask1,mask2,m1,m2] <;> rfl
  · skip
    have m1 := he.mask1
    rw [field,SeenSize.ethRead_eq] at m1
    have m2 := he.mask2
    rw [field,SeenSize.ethRead_eq] at m2
    simp (config := {decide := true}) only [getPutSame,getPutOther,getNext,s66,s67,s68,s69,s70,s71,s72,s73,s74,s75,s76,s77,hb,hi,Lantern.Reference.PayloadVote.word,field,SeenSize.ethRead_eq,u64At,nibbles,pairs,merge,mask1,mask2,m1,m2] <;> rfl

end Lantern.Proofs.ARM64.lantern_payload_vote
