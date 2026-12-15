import LanternProofs.ARM64.lantern_parent_room.Withdrawals

namespace Lantern.Proofs.ARM64.lantern_parent_room

open Arm64 Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ParentRoom Lantern.Models
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision (Word)

set_option maxRecDepth 4096
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

open Lantern.Proofs.ParentRoom

set_option maxHeartbeats 4000000

def consolidationsTrace (e : Env) (a : Args) :=
  [readEvent e 28 (a.view+32),
   readEvent e 29 (a.view+48),
   quietEvent e 30,
   quietEvent e 31,
   readEvent e 32 (a.view+40),
   readEvent e 33 (a.view+104),
   quietEvent e 34,
   quietEvent e 35,
   quietEvent e 36,
   quietEvent e 37]

theorem doConsolidations {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) {s28 : State}
    (p28 : At e s28 28)
    (hi : get s28 10 = test2 m a) :
    ∃ t, At e t 38 ∧
      get t 10 = test3 m a ∧
      Fragment e s28 t (consolidationsTrace e a) := by
  let s29 := (put s28 13 (addr (u64At m (a.view+32)))).advancePC
  have p29 : At e s29 29 := (p28.write (d := 13) (by decide) _).next
  have w28 := readWordStep (i := ⟨28,by decide⟩) ha p28 (reg := 13) (off := 32) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s30 := (put s29 12 (addr (u64At m (a.view+48)))).advancePC
  have p30 : At e s30 30 := (p29.write (d := 12) (by decide) _).next
  have w29 := readWordStep (i := ⟨29,by decide⟩) ha p29 (reg := 12) (off := 48) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s31 := (put s30 12 (get s30 12 - get s30 13)).advancePC
  have p31 : At e s31 31 := (p30.write (d := 12) (by decide) _).next
  have w30 := quietStep (i := ⟨30,by decide⟩) ha p30.frame p30.pc rfl rfl
    (show eval a.preset e.prog 30 s30 = s31 from subRegStep ..) ⟨rfl,rfl⟩
  let s32 := (put s31 12 (get s31 12 >>> 3)).advancePC
  have p32 : At e s32 32 := (p31.write (d := 12) (by decide) _).next
  have w31 := quietStep (i := ⟨31,by decide⟩) ha p31.frame p31.pc rfl rfl
    (show eval a.preset e.prog 31 s31 = s32 from rfl) ⟨rfl,rfl⟩
  let s33 := (put s32 14 (addr (u64At m (a.view+40)))).advancePC
  have p33 : At e s33 33 := (p32.write (d := 14) (by decide) _).next
  have w32 := readWordStep (i := ⟨32,by decide⟩) ha p32 (reg := 14) (off := 40) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s34 := (put s33 13 (addr (u64At m (a.view+104)))).advancePC
  have p34 : At e s34 34 := (p33.write (d := 13) (by decide) _).next
  have w33 := readWordStep (i := ⟨33,by decide⟩) ha p33 (reg := 13) (off := 104) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s35 := (put s34 14 (get s34 14 + get s34 13)).advancePC
  have p35 : At e s35 35 := (p34.write (d := 14) (by decide) _).next
  have w34 := quietStep (i := ⟨34,by decide⟩) ha p34.frame p34.pc rfl rfl
    (show eval a.preset e.prog 34 s34 = s35 from addRegStep ..) ⟨rfl,rfl⟩
  let s36 := (put s35 14 (get s35 14 <<< 1)).advancePC
  have p36 : At e s36 36 := (p35.write (d := 14) (by decide) _).next
  have w35 := quietStep (i := ⟨35,by decide⟩) ha p35.frame p35.pc rfl rfl
    (show eval a.preset e.prog 35 s35 = s36 from rfl) ⟨rfl,rfl⟩
  let s37 := (put s36 12 (get s36 12 - get s36 14)).advancePC
  have p37 : At e s37 37 := (p36.write (d := 12) (by decide) _).next
  have w36 := quietStep (i := ⟨36,by decide⟩) ha p36.frame p36.pc rfl rfl
    (show eval a.preset e.prog 36 s36 = s37 from subRegStep ..) ⟨rfl,rfl⟩
  let s38 := (put s37 10 (get s37 10 ||| get s37 12)).advancePC
  have p38 : At e s38 38 := (p37.write (d := 10) (by decide) _).next
  have w37 := quietStep (i := ⟨37,by decide⟩) ha p37.frame p37.pc rfl rfl
    (show eval a.preset e.prog 37 s37 = s38 from regOr _ _ 10 12) ⟨rfl,rfl⟩
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w28 w29) w30) w31) w32) w33) w34) w35) w36) w37)
  refine ⟨s38,p38,?_,all⟩
  · skip
    simp (config := {decide := true}) only [getPutSame,getPutOther,getNext,s29,s30,s31,s32,s33,s34,s35,s36,s37,s38,hi,test3,difference,field,SeenSize.ethRead_eq,scale,BitVec.ofNat_add,BitVec.add_assoc] <;> rfl

end Lantern.Proofs.ARM64.lantern_parent_room
