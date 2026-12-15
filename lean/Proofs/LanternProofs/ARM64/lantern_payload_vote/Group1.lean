import LanternProofs.ARM64.lantern_payload_vote.Read1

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

def group1Trace (e : Env) (a : Args) :=
  [quietEvent e 35,
   quietEvent e 36,
   readEvent e 37 (a.view+0),
   quietEvent e 38,
   quietEvent e 39,
   quietEvent e 40,
   quietEvent e 41,
   quietEvent e 42,
   readEvent e 43 (a.view+8),
   quietEvent e 44,
   quietEvent e 45,
   quietEvent e 46]

theorem doGroup1 {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) {s35 : State}
    (p35 : At e s35 35)
    (hb : get s35 12 = matching m a 1)
    (hi : get s35 10 = accumulate m a 1) :
    ∃ t, At e t 47 ∧
      get t 12 = nibbles (matching m a 1) ∧
      get t 10 = accumulate m a 1 ∧
      Fragment e s35 t (group1Trace e a) := by
  let s36 := (put s35 13 (get s35 12)).advancePC
  have p36 : At e s36 36 := (p35.write (d := 13) (by decide) _).next
  have w35 := quietStep (i := ⟨35,by decide⟩) ha p35.frame p35.pc rfl rfl
    (show eval a.preset e.prog 35 s35 = s36 from regCopy _ _ 13 12) ⟨rfl,rfl⟩
  let s37 := (put s36 13 (get s36 13 >>> 1)).advancePC
  have p37 : At e s37 37 := (p36.write (d := 13) (by decide) _).next
  have w36 := quietStep (i := ⟨36,by decide⟩) ha p36.frame p36.pc rfl rfl
    (show eval a.preset e.prog 36 s36 = s37 from rfl) ⟨rfl,rfl⟩
  let s38 := (put s37 15 (addr (u64At m (a.view+0)))).advancePC
  have p38 : At e s38 38 := (p37.write (d := 15) (by decide) _).next
  have w37 := readWordStep (i := ⟨37,by decide⟩) ha p37 (reg := 15) (off := 0) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s39 := (put s38 13 (get s38 13 &&& get s38 15)).advancePC
  have p39 : At e s39 39 := (p38.write (d := 13) (by decide) _).next
  have w38 := quietStep (i := ⟨38,by decide⟩) ha p38.frame p38.pc rfl rfl
    (show eval a.preset e.prog 38 s38 = s39 from regAnd _ _ 13 15) ⟨rfl,rfl⟩
  let s40 := (put s39 12 (get s39 12 &&& get s39 15)).advancePC
  have p40 : At e s40 40 := (p39.write (d := 12) (by decide) _).next
  have w39 := quietStep (i := ⟨39,by decide⟩) ha p39.frame p39.pc rfl rfl
    (show eval a.preset e.prog 39 s39 = s40 from regAnd _ _ 12 15) ⟨rfl,rfl⟩
  let s41 := (put s40 12 (get s40 12 + get s40 13)).advancePC
  have p41 : At e s41 41 := (p40.write (d := 12) (by decide) _).next
  have w40 := quietStep (i := ⟨40,by decide⟩) ha p40.frame p40.pc rfl rfl
    (show eval a.preset e.prog 40 s40 = s41 from addRegStep ..) ⟨rfl,rfl⟩
  let s42 := (put s41 13 (get s41 12)).advancePC
  have p42 : At e s42 42 := (p41.write (d := 13) (by decide) _).next
  have w41 := quietStep (i := ⟨41,by decide⟩) ha p41.frame p41.pc rfl rfl
    (show eval a.preset e.prog 41 s41 = s42 from regCopy _ _ 13 12) ⟨rfl,rfl⟩
  let s43 := (put s42 13 (get s42 13 >>> 2)).advancePC
  have p43 : At e s43 43 := (p42.write (d := 13) (by decide) _).next
  have w42 := quietStep (i := ⟨42,by decide⟩) ha p42.frame p42.pc rfl rfl
    (show eval a.preset e.prog 42 s42 = s43 from rfl) ⟨rfl,rfl⟩
  let s44 := (put s43 15 (addr (u64At m (a.view+8)))).advancePC
  have p44 : At e s44 44 := (p43.write (d := 15) (by decide) _).next
  have w43 := readWordStep (i := ⟨43,by decide⟩) ha p43 (reg := 15) (off := 8) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s45 := (put s44 13 (get s44 13 &&& get s44 15)).advancePC
  have p45 : At e s45 45 := (p44.write (d := 13) (by decide) _).next
  have w44 := quietStep (i := ⟨44,by decide⟩) ha p44.frame p44.pc rfl rfl
    (show eval a.preset e.prog 44 s44 = s45 from regAnd _ _ 13 15) ⟨rfl,rfl⟩
  let s46 := (put s45 12 (get s45 12 &&& get s45 15)).advancePC
  have p46 : At e s46 46 := (p45.write (d := 12) (by decide) _).next
  have w45 := quietStep (i := ⟨45,by decide⟩) ha p45.frame p45.pc rfl rfl
    (show eval a.preset e.prog 45 s45 = s46 from regAnd _ _ 12 15) ⟨rfl,rfl⟩
  let s47 := (put s46 12 (get s46 12 + get s46 13)).advancePC
  have p47 : At e s47 47 := (p46.write (d := 12) (by decide) _).next
  have w46 := quietStep (i := ⟨46,by decide⟩) ha p46.frame p46.pc rfl rfl
    (show eval a.preset e.prog 46 s46 = s47 from addRegStep ..) ⟨rfl,rfl⟩
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w35 w36) w37) w38) w39) w40) w41) w42) w43) w44) w45) w46)
  refine ⟨s47,p47,?_,?_,all⟩
  · skip
    have m1 := he.mask1
    rw [field,SeenSize.ethRead_eq] at m1
    have m2 := he.mask2
    rw [field,SeenSize.ethRead_eq] at m2
    simp (config := {decide := true}) only [getPutSame,getPutOther,getNext,s36,s37,s38,s39,s40,s41,s42,s43,s44,s45,s46,s47,hb,hi,Lantern.Reference.PayloadVote.word,field,SeenSize.ethRead_eq,u64At,nibbles,pairs,merge,mask1,mask2,m1,m2] <;> rfl
  · skip
    have m1 := he.mask1
    rw [field,SeenSize.ethRead_eq] at m1
    have m2 := he.mask2
    rw [field,SeenSize.ethRead_eq] at m2
    simp (config := {decide := true}) only [getPutSame,getPutOther,getNext,s36,s37,s38,s39,s40,s41,s42,s43,s44,s45,s46,s47,hb,hi,Lantern.Reference.PayloadVote.word,field,SeenSize.ethRead_eq,u64At,nibbles,pairs,merge,mask1,mask2,m1,m2] <;> rfl

end Lantern.Proofs.ARM64.lantern_payload_vote
