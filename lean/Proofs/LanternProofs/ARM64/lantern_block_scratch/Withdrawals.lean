import LanternProofs.ARM64.lantern_block_scratch.LoadWithdrawals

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

def withdrawalsTrace (e : Env) (_a : Args) :=
  [quietEvent e 25,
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

theorem doWithdrawals {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (_he : Entry m a) (ha : admitted e m a) {s25 : State}
    (p25 : At e s25 25)
    (hi : get s25 10 = test1 m a)
    (hb : get s25 12 = addr (field m a 24)) :
    ∃ t, At e t 39 ∧
      get t 10 = test2 m a ∧
      Fragment e s25 t (withdrawalsTrace e a) := by
  let s26 := (put s25 13 (get s25 12)).advancePC
  have p26 : At e s26 26 := (p25.write (d := 13) (by decide) _).next
  have w25 := quietStep (i := ⟨25,by decide⟩) ha p25.frame p25.pc rfl rfl
    (show eval a.preset e.prog 25 s25 = s26 from regCopy _ _ 13 12) ⟨rfl,rfl⟩
  let s27 := (put s26 13 (get s26 13 - get s26 10)).advancePC
  have p27 : At e s27 27 := (p26.write (d := 13) (by decide) _).next
  have w26 := quietStep (i := ⟨26,by decide⟩) ha p26.frame p26.pc rfl rfl
    (show eval a.preset e.prog 26 s26 = s27 from subRegStep ..) ⟨rfl,rfl⟩
  let s28 := (put s27 15 (0)).advancePC
  have p28 : At e s28 28 := (p27.write (d := 15) (by decide) _).next
  have w27 := quietStep (i := ⟨27,by decide⟩) ha p27.frame p27.pc rfl rfl
    (show eval a.preset e.prog 27 s27 = s28 from movZStep _ _ 15 0) ⟨rfl,rfl⟩
  let s29 := (put s28 15 (get s28 15 - 1)).advancePC
  have p29 : At e s29 29 := (p28.write (d := 15) (by decide) _).next
  have w28 := quietStep (i := ⟨28,by decide⟩) ha p28.frame p28.pc rfl rfl
    (show eval a.preset e.prog 28 s28 = s29 from decrease _ _ 15) ⟨rfl,rfl⟩
  let s30 := (put s29 15 (get s29 15 - get s29 12)).advancePC
  have p30 : At e s30 30 := (p29.write (d := 15) (by decide) _).next
  have w29 := quietStep (i := ⟨29,by decide⟩) ha p29.frame p29.pc rfl rfl
    (show eval a.preset e.prog 29 s29 = s30 from subRegStep ..) ⟨rfl,rfl⟩
  let s31 := (put s30 12 (get s30 10)).advancePC
  have p31 : At e s31 31 := (p30.write (d := 12) (by decide) _).next
  have w30 := quietStep (i := ⟨30,by decide⟩) ha p30.frame p30.pc rfl rfl
    (show eval a.preset e.prog 30 s30 = s31 from regCopy _ _ 12 10) ⟨rfl,rfl⟩
  let s32 := (put s31 12 (get s31 12 ||| get s31 15)).advancePC
  have p32 : At e s32 32 := (p31.write (d := 12) (by decide) _).next
  have w31 := quietStep (i := ⟨31,by decide⟩) ha p31.frame p31.pc rfl rfl
    (show eval a.preset e.prog 31 s31 = s32 from regOr _ _ 12 15) ⟨rfl,rfl⟩
  let s33 := (put s32 12 (get s32 12 &&& get s32 13)).advancePC
  have p33 : At e s33 33 := (p32.write (d := 12) (by decide) _).next
  have w32 := quietStep (i := ⟨32,by decide⟩) ha p32.frame p32.pc rfl rfl
    (show eval a.preset e.prog 32 s32 = s33 from regAnd _ _ 12 13) ⟨rfl,rfl⟩
  let s34 := (put s33 15 (get s33 15 &&& get s33 10)).advancePC
  have p34 : At e s34 34 := (p33.write (d := 15) (by decide) _).next
  have w33 := quietStep (i := ⟨33,by decide⟩) ha p33.frame p33.pc rfl rfl
    (show eval a.preset e.prog 33 s33 = s34 from regAnd _ _ 15 10) ⟨rfl,rfl⟩
  let s35 := (put s34 12 (get s34 12 ||| get s34 15)).advancePC
  have p35 : At e s35 35 := (p34.write (d := 12) (by decide) _).next
  have w34 := quietStep (i := ⟨34,by decide⟩) ha p34.frame p34.pc rfl rfl
    (show eval a.preset e.prog 34 s34 = s35 from regOr _ _ 12 15) ⟨rfl,rfl⟩
  let s36 := (put s35 12 (get s35 12 >>> 63)).advancePC
  have p36 : At e s36 36 := (p35.write (d := 12) (by decide) _).next
  have w35 := quietStep (i := ⟨35,by decide⟩) ha p35.frame p35.pc rfl rfl
    (show eval a.preset e.prog 35 s35 = s36 from rfl) ⟨rfl,rfl⟩
  let s37 := (put s36 12 (get s36 12 - 1)).advancePC
  have p37 : At e s37 37 := (p36.write (d := 12) (by decide) _).next
  have w36 := quietStep (i := ⟨36,by decide⟩) ha p36.frame p36.pc rfl rfl
    (show eval a.preset e.prog 36 s36 = s37 from decrease _ _ 12) ⟨rfl,rfl⟩
  let s38 := (put s37 13 (get s37 13 &&& get s37 12)).advancePC
  have p38 : At e s38 38 := (p37.write (d := 13) (by decide) _).next
  have w37 := quietStep (i := ⟨37,by decide⟩) ha p37.frame p37.pc rfl rfl
    (show eval a.preset e.prog 37 s37 = s38 from regAnd _ _ 13 12) ⟨rfl,rfl⟩
  let s39 := (put s38 10 (get s38 10 + get s38 13)).advancePC
  have p39 : At e s39 39 := (p38.write (d := 10) (by decide) _).next
  have w38 := quietStep (i := ⟨38,by decide⟩) ha p38.frame p38.pc rfl rfl
    (show eval a.preset e.prog 38 s38 = s39 from addRegStep ..) ⟨rfl,rfl⟩
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w25 w26) w27) w28) w29) w30) w31) w32) w33) w34) w35) w36) w37) w38)
  refine ⟨s39,p39,?_,all⟩
  · skip
    simp (config := {decide := true}) only [getPutSame,getPutOther,getNext,s26,s27,s28,s29,s30,s31,s32,s33,s34,s35,s36,s37,s38,s39,hi,hb,test2,choose,field,SeenSize.ethRead_eq] <;> rfl

end Lantern.Proofs.ARM64.lantern_block_scratch
