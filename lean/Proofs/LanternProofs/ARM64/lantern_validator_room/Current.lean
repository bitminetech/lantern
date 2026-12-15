import LanternProofs.ARM64.lantern_validator_room.Previous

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

def currentTrace (e : Env) (a : Args) :=
  [readEvent e 32 (a.view+72),
   readEvent e 33 (a.view+88),
   quietEvent e 34,
   readEvent e 35 (a.view+80),
   quietEvent e 36,
   quietEvent e 37,
   quietEvent e 38,
   quietEvent e 39,
   quietEvent e 40,
   quietEvent e 41,
   quietEvent e 42,
   quietEvent e 43]

theorem doCurrent {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) {s32 : State}
    (p32 : At e s32 32)
    (hi : get s32 10 = test3 m a) :
    ∃ t, At e t 44 ∧
      get t 10 = test4 m a ∧
      Fragment e s32 t (currentTrace e a) := by
  let s33 := (put s32 13 (addr (u64At m (a.view+72)))).advancePC
  have p33 : At e s33 33 := (p32.write (d := 13) (by decide) _).next
  have w32 := readWordStep (i := ⟨32,by decide⟩) ha p32 (reg := 13) (off := 72) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s34 := (put s33 12 (addr (u64At m (a.view+88)))).advancePC
  have p34 : At e s34 34 := (p33.write (d := 12) (by decide) _).next
  have w33 := readWordStep (i := ⟨33,by decide⟩) ha p33 (reg := 12) (off := 88) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s35 := (put s34 12 (get s34 12 - get s34 13)).advancePC
  have p35 : At e s35 35 := (p34.write (d := 12) (by decide) _).next
  have w34 := quietStep (i := ⟨34,by decide⟩) ha p34.frame p34.pc rfl rfl
    (show eval a.preset e.prog 34 s34 = s35 from subRegStep ..) ⟨rfl,rfl⟩
  let s36 := (put s35 13 (addr (u64At m (a.view+80)))).advancePC
  have p36 : At e s36 36 := (p35.write (d := 13) (by decide) _).next
  have w35 := readWordStep (i := ⟨35,by decide⟩) ha p35 (reg := 13) (off := 80) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s37 := (put s36 12 (get s36 12 - get s36 13)).advancePC
  have p37 : At e s37 37 := (p36.write (d := 12) (by decide) _).next
  have w36 := quietStep (i := ⟨36,by decide⟩) ha p36.frame p36.pc rfl rfl
    (show eval a.preset e.prog 36 s36 = s37 from subRegStep ..) ⟨rfl,rfl⟩
  let s38 := (put s37 13 (get s37 10)).advancePC
  have p38 : At e s38 38 := (p37.write (d := 13) (by decide) _).next
  have w37 := quietStep (i := ⟨37,by decide⟩) ha p37.frame p37.pc rfl rfl
    (show eval a.preset e.prog 37 s37 = s38 from regCopy _ _ 13 10) ⟨rfl,rfl⟩
  let s39 := (put s38 13 (get s38 13 - get s38 12)).advancePC
  have p39 : At e s39 39 := (p38.write (d := 13) (by decide) _).next
  have w38 := quietStep (i := ⟨38,by decide⟩) ha p38.frame p38.pc rfl rfl
    (show eval a.preset e.prog 38 s38 = s39 from subRegStep ..) ⟨rfl,rfl⟩
  let s40 := (put s39 12 (get s39 12 ||| get s39 13)).advancePC
  have p40 : At e s40 40 := (p39.write (d := 12) (by decide) _).next
  have w39 := quietStep (i := ⟨39,by decide⟩) ha p39.frame p39.pc rfl rfl
    (show eval a.preset e.prog 39 s39 = s40 from regOr _ _ 12 13) ⟨rfl,rfl⟩
  let s41 := (put s40 12 (get s40 12 >>> 63)).advancePC
  have p41 : At e s41 41 := (p40.write (d := 12) (by decide) _).next
  have w40 := quietStep (i := ⟨40,by decide⟩) ha p40.frame p40.pc rfl rfl
    (show eval a.preset e.prog 40 s40 = s41 from rfl) ⟨rfl,rfl⟩
  let s42 := (put s41 12 (get s41 12 - 1)).advancePC
  have p42 : At e s42 42 := (p41.write (d := 12) (by decide) _).next
  have w41 := quietStep (i := ⟨41,by decide⟩) ha p41.frame p41.pc rfl rfl
    (show eval a.preset e.prog 41 s41 = s42 from decrease _ _ 12) ⟨rfl,rfl⟩
  let s43 := (put s42 13 (get s42 13 &&& get s42 12)).advancePC
  have p43 : At e s43 43 := (p42.write (d := 13) (by decide) _).next
  have w42 := quietStep (i := ⟨42,by decide⟩) ha p42.frame p42.pc rfl rfl
    (show eval a.preset e.prog 42 s42 = s43 from regAnd _ _ 13 12) ⟨rfl,rfl⟩
  let s44 := (put s43 10 (get s43 10 - get s43 13)).advancePC
  have p44 : At e s44 44 := (p43.write (d := 10) (by decide) _).next
  have w43 := quietStep (i := ⟨43,by decide⟩) ha p43.frame p43.pc rfl rfl
    (show eval a.preset e.prog 43 s43 = s44 from subRegStep ..) ⟨rfl,rfl⟩
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w32 w33) w34) w35) w36) w37) w38) w39) w40) w41) w42) w43)
  refine ⟨s44,p44,?_,all⟩
  · skip
    simp (config := {decide := true}) only [getPutSame,getPutOther,getNext,s33,s34,s35,s36,s37,s38,s39,s40,s41,s42,s43,s44,hi,test4,choose,space,field,SeenSize.ethRead_eq,BitVec.ushiftRight_zero] <;> rfl

end Lantern.Proofs.ARM64.lantern_validator_room
