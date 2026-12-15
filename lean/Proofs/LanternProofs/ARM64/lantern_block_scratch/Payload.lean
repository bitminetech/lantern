import LanternProofs.ARM64.lantern_block_scratch.LoadPayload

namespace Lantern.Proofs.ARM64.lantern_block_scratch

open Arm64 Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.BlockScratch Lantern.Models
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision (Word)

set_option maxRecDepth 4096
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

open Lantern.Proofs.BlockScratch

set_option maxHeartbeats 4000000

def payloadTrace (e : Env) (_a : Args) :=
  [quietEvent e 40,
   quietEvent e 41,
   quietEvent e 42,
   quietEvent e 43,
   quietEvent e 44,
   quietEvent e 45,
   quietEvent e 46,
   quietEvent e 47,
   quietEvent e 48,
   quietEvent e 49,
   quietEvent e 50,
   quietEvent e 51,
   quietEvent e 52,
   quietEvent e 53]

theorem doPayload {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (_he : Entry m a) (ha : admitted e m a) {s40 : State}
    (p40 : At e s40 40)
    (hi : get s40 10 = test2 m a)
    (hb : get s40 12 = addr (field m a 32)) :
    ∃ t, At e t 54 ∧
      get t 10 = test3 m a ∧
      Fragment e s40 t (payloadTrace e a) := by
  let s41 := (put s40 13 (get s40 12)).advancePC
  have p41 : At e s41 41 := (p40.write (d := 13) (by decide) _).next
  have w40 := quietStep (i := ⟨40,by decide⟩) ha p40.frame p40.pc rfl rfl
    (show eval a.preset e.prog 40 s40 = s41 from regCopy _ _ 13 12) ⟨rfl,rfl⟩
  let s42 := (put s41 13 (get s41 13 - get s41 10)).advancePC
  have p42 : At e s42 42 := (p41.write (d := 13) (by decide) _).next
  have w41 := quietStep (i := ⟨41,by decide⟩) ha p41.frame p41.pc rfl rfl
    (show eval a.preset e.prog 41 s41 = s42 from subRegStep ..) ⟨rfl,rfl⟩
  let s43 := (put s42 15 (0)).advancePC
  have p43 : At e s43 43 := (p42.write (d := 15) (by decide) _).next
  have w42 := quietStep (i := ⟨42,by decide⟩) ha p42.frame p42.pc rfl rfl
    (show eval a.preset e.prog 42 s42 = s43 from movZStep _ _ 15 0) ⟨rfl,rfl⟩
  let s44 := (put s43 15 (get s43 15 - 1)).advancePC
  have p44 : At e s44 44 := (p43.write (d := 15) (by decide) _).next
  have w43 := quietStep (i := ⟨43,by decide⟩) ha p43.frame p43.pc rfl rfl
    (show eval a.preset e.prog 43 s43 = s44 from decrease _ _ 15) ⟨rfl,rfl⟩
  let s45 := (put s44 15 (get s44 15 - get s44 12)).advancePC
  have p45 : At e s45 45 := (p44.write (d := 15) (by decide) _).next
  have w44 := quietStep (i := ⟨44,by decide⟩) ha p44.frame p44.pc rfl rfl
    (show eval a.preset e.prog 44 s44 = s45 from subRegStep ..) ⟨rfl,rfl⟩
  let s46 := (put s45 12 (get s45 10)).advancePC
  have p46 : At e s46 46 := (p45.write (d := 12) (by decide) _).next
  have w45 := quietStep (i := ⟨45,by decide⟩) ha p45.frame p45.pc rfl rfl
    (show eval a.preset e.prog 45 s45 = s46 from regCopy _ _ 12 10) ⟨rfl,rfl⟩
  let s47 := (put s46 12 (get s46 12 ||| get s46 15)).advancePC
  have p47 : At e s47 47 := (p46.write (d := 12) (by decide) _).next
  have w46 := quietStep (i := ⟨46,by decide⟩) ha p46.frame p46.pc rfl rfl
    (show eval a.preset e.prog 46 s46 = s47 from regOr _ _ 12 15) ⟨rfl,rfl⟩
  let s48 := (put s47 12 (get s47 12 &&& get s47 13)).advancePC
  have p48 : At e s48 48 := (p47.write (d := 12) (by decide) _).next
  have w47 := quietStep (i := ⟨47,by decide⟩) ha p47.frame p47.pc rfl rfl
    (show eval a.preset e.prog 47 s47 = s48 from regAnd _ _ 12 13) ⟨rfl,rfl⟩
  let s49 := (put s48 15 (get s48 15 &&& get s48 10)).advancePC
  have p49 : At e s49 49 := (p48.write (d := 15) (by decide) _).next
  have w48 := quietStep (i := ⟨48,by decide⟩) ha p48.frame p48.pc rfl rfl
    (show eval a.preset e.prog 48 s48 = s49 from regAnd _ _ 15 10) ⟨rfl,rfl⟩
  let s50 := (put s49 12 (get s49 12 ||| get s49 15)).advancePC
  have p50 : At e s50 50 := (p49.write (d := 12) (by decide) _).next
  have w49 := quietStep (i := ⟨49,by decide⟩) ha p49.frame p49.pc rfl rfl
    (show eval a.preset e.prog 49 s49 = s50 from regOr _ _ 12 15) ⟨rfl,rfl⟩
  let s51 := (put s50 12 (get s50 12 >>> 63)).advancePC
  have p51 : At e s51 51 := (p50.write (d := 12) (by decide) _).next
  have w50 := quietStep (i := ⟨50,by decide⟩) ha p50.frame p50.pc rfl rfl
    (show eval a.preset e.prog 50 s50 = s51 from rfl) ⟨rfl,rfl⟩
  let s52 := (put s51 12 (get s51 12 - 1)).advancePC
  have p52 : At e s52 52 := (p51.write (d := 12) (by decide) _).next
  have w51 := quietStep (i := ⟨51,by decide⟩) ha p51.frame p51.pc rfl rfl
    (show eval a.preset e.prog 51 s51 = s52 from decrease _ _ 12) ⟨rfl,rfl⟩
  let s53 := (put s52 13 (get s52 13 &&& get s52 12)).advancePC
  have p53 : At e s53 53 := (p52.write (d := 13) (by decide) _).next
  have w52 := quietStep (i := ⟨52,by decide⟩) ha p52.frame p52.pc rfl rfl
    (show eval a.preset e.prog 52 s52 = s53 from regAnd _ _ 13 12) ⟨rfl,rfl⟩
  let s54 := (put s53 10 (get s53 10 + get s53 13)).advancePC
  have p54 : At e s54 54 := (p53.write (d := 10) (by decide) _).next
  have w53 := quietStep (i := ⟨53,by decide⟩) ha p53.frame p53.pc rfl rfl
    (show eval a.preset e.prog 53 s53 = s54 from addRegStep ..) ⟨rfl,rfl⟩
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w40 w41) w42) w43) w44) w45) w46) w47) w48) w49) w50) w51) w52) w53)
  refine ⟨s54,p54,?_,all⟩
  · skip
    simp (config := {decide := true}) only [getPutSame,getPutOther,getNext,s41,s42,s43,s44,s45,s46,s47,s48,s49,s50,s51,s52,s53,s54,hi,hb,test3,choose,field,SeenSize.ethRead_eq] <;> rfl

end Lantern.Proofs.ARM64.lantern_block_scratch
