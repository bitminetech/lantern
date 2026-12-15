import LanternProofs.ARM64.lantern_validator_room.Balances

namespace Lantern.Proofs.ARM64.lantern_validator_room

open Arm64 Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ValidatorRoom Lantern.Models
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision (Word)

set_option maxRecDepth 4096
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

open Lantern.Proofs.ValidatorRoom

set_option maxHeartbeats 4000000

def previousTrace (e : Env) (a : Args) :=
  [readEvent e 20 (a.view+48),
   readEvent e 21 (a.view+64),
   quietEvent e 22,
   readEvent e 23 (a.view+56),
   quietEvent e 24,
   quietEvent e 25,
   quietEvent e 26,
   quietEvent e 27,
   quietEvent e 28,
   quietEvent e 29,
   quietEvent e 30,
   quietEvent e 31]

theorem doPrevious {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) {s20 : State}
    (p20 : At e s20 20)
    (hi : get s20 10 = test2 m a) :
    ∃ t, At e t 32 ∧
      get t 10 = test3 m a ∧
      Fragment e s20 t (previousTrace e a) := by
  let s21 := (put s20 13 (addr (u64At m (a.view+48)))).advancePC
  have p21 : At e s21 21 := (p20.write (d := 13) (by decide) _).next
  have w20 := readWordStep (i := ⟨20,by decide⟩) ha p20 (reg := 13) (off := 48) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s22 := (put s21 12 (addr (u64At m (a.view+64)))).advancePC
  have p22 : At e s22 22 := (p21.write (d := 12) (by decide) _).next
  have w21 := readWordStep (i := ⟨21,by decide⟩) ha p21 (reg := 12) (off := 64) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s23 := (put s22 12 (get s22 12 - get s22 13)).advancePC
  have p23 : At e s23 23 := (p22.write (d := 12) (by decide) _).next
  have w22 := quietStep (i := ⟨22,by decide⟩) ha p22.frame p22.pc rfl rfl
    (show eval a.preset e.prog 22 s22 = s23 from subRegStep ..) ⟨rfl,rfl⟩
  let s24 := (put s23 13 (addr (u64At m (a.view+56)))).advancePC
  have p24 : At e s24 24 := (p23.write (d := 13) (by decide) _).next
  have w23 := readWordStep (i := ⟨23,by decide⟩) ha p23 (reg := 13) (off := 56) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s25 := (put s24 12 (get s24 12 - get s24 13)).advancePC
  have p25 : At e s25 25 := (p24.write (d := 12) (by decide) _).next
  have w24 := quietStep (i := ⟨24,by decide⟩) ha p24.frame p24.pc rfl rfl
    (show eval a.preset e.prog 24 s24 = s25 from subRegStep ..) ⟨rfl,rfl⟩
  let s26 := (put s25 13 (get s25 10)).advancePC
  have p26 : At e s26 26 := (p25.write (d := 13) (by decide) _).next
  have w25 := quietStep (i := ⟨25,by decide⟩) ha p25.frame p25.pc rfl rfl
    (show eval a.preset e.prog 25 s25 = s26 from regCopy _ _ 13 10) ⟨rfl,rfl⟩
  let s27 := (put s26 13 (get s26 13 - get s26 12)).advancePC
  have p27 : At e s27 27 := (p26.write (d := 13) (by decide) _).next
  have w26 := quietStep (i := ⟨26,by decide⟩) ha p26.frame p26.pc rfl rfl
    (show eval a.preset e.prog 26 s26 = s27 from subRegStep ..) ⟨rfl,rfl⟩
  let s28 := (put s27 12 (get s27 12 ||| get s27 13)).advancePC
  have p28 : At e s28 28 := (p27.write (d := 12) (by decide) _).next
  have w27 := quietStep (i := ⟨27,by decide⟩) ha p27.frame p27.pc rfl rfl
    (show eval a.preset e.prog 27 s27 = s28 from regOr _ _ 12 13) ⟨rfl,rfl⟩
  let s29 := (put s28 12 (get s28 12 >>> 63)).advancePC
  have p29 : At e s29 29 := (p28.write (d := 12) (by decide) _).next
  have w28 := quietStep (i := ⟨28,by decide⟩) ha p28.frame p28.pc rfl rfl
    (show eval a.preset e.prog 28 s28 = s29 from rfl) ⟨rfl,rfl⟩
  let s30 := (put s29 12 (get s29 12 - 1)).advancePC
  have p30 : At e s30 30 := (p29.write (d := 12) (by decide) _).next
  have w29 := quietStep (i := ⟨29,by decide⟩) ha p29.frame p29.pc rfl rfl
    (show eval a.preset e.prog 29 s29 = s30 from decrease _ _ 12) ⟨rfl,rfl⟩
  let s31 := (put s30 13 (get s30 13 &&& get s30 12)).advancePC
  have p31 : At e s31 31 := (p30.write (d := 13) (by decide) _).next
  have w30 := quietStep (i := ⟨30,by decide⟩) ha p30.frame p30.pc rfl rfl
    (show eval a.preset e.prog 30 s30 = s31 from regAnd _ _ 13 12) ⟨rfl,rfl⟩
  let s32 := (put s31 10 (get s31 10 - get s31 13)).advancePC
  have p32 : At e s32 32 := (p31.write (d := 10) (by decide) _).next
  have w31 := quietStep (i := ⟨31,by decide⟩) ha p31.frame p31.pc rfl rfl
    (show eval a.preset e.prog 31 s31 = s32 from subRegStep ..) ⟨rfl,rfl⟩
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w20 w21) w22) w23) w24) w25) w26) w27) w28) w29) w30) w31)
  refine ⟨s32,p32,?_,all⟩
  · skip
    simp (config := {decide := true}) only [getPutSame,getPutOther,getNext,s21,s22,s23,s24,s25,s26,s27,s28,s29,s30,s31,s32,hi,test3,choose,space,field,SeenSize.ethRead_eq,BitVec.ushiftRight_zero] <;> rfl

end Lantern.Proofs.ARM64.lantern_validator_room
