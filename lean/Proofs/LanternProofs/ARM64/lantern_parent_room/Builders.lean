import LanternProofs.ARM64.lantern_parent_room.Consolidations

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

def buildersTrace (e : Env) (a : Args) :=
  [readEvent e 38 (a.view+48),
   readEvent e 39 (a.view+64),
   quietEvent e 40,
   quietEvent e 41,
   readEvent e 42 (a.view+56),
   readEvent e 43 (a.view+112),
   quietEvent e 44,
   quietEvent e 45,
   quietEvent e 46,
   quietEvent e 47,
   quietEvent e 48,
   quietEvent e 49,
   quietEvent e 50]

theorem doBuilders {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) {s38 : State}
    (p38 : At e s38 38)
    (hi : get s38 10 = test3 m a) :
    ∃ t, At e t 51 ∧
      get t 10 = test4 m a ∧
      Fragment e s38 t (buildersTrace e a) := by
  let s39 := (put s38 13 (addr (u64At m (a.view+48)))).advancePC
  have p39 : At e s39 39 := (p38.write (d := 13) (by decide) _).next
  have w38 := readWordStep (i := ⟨38,by decide⟩) ha p38 (reg := 13) (off := 48) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s40 := (put s39 12 (addr (u64At m (a.view+64)))).advancePC
  have p40 : At e s40 40 := (p39.write (d := 12) (by decide) _).next
  have w39 := readWordStep (i := ⟨39,by decide⟩) ha p39 (reg := 12) (off := 64) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s41 := (put s40 12 (get s40 12 - get s40 13)).advancePC
  have p41 : At e s41 41 := (p40.write (d := 12) (by decide) _).next
  have w40 := quietStep (i := ⟨40,by decide⟩) ha p40.frame p40.pc rfl rfl
    (show eval a.preset e.prog 40 s40 = s41 from subRegStep ..) ⟨rfl,rfl⟩
  let s42 := (put s41 12 (get s41 12 >>> 3)).advancePC
  have p42 : At e s42 42 := (p41.write (d := 12) (by decide) _).next
  have w41 := quietStep (i := ⟨41,by decide⟩) ha p41.frame p41.pc rfl rfl
    (show eval a.preset e.prog 41 s41 = s42 from rfl) ⟨rfl,rfl⟩
  let s43 := (put s42 14 (addr (u64At m (a.view+56)))).advancePC
  have p43 : At e s43 43 := (p42.write (d := 14) (by decide) _).next
  have w42 := readWordStep (i := ⟨42,by decide⟩) ha p42 (reg := 14) (off := 56) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s44 := (put s43 13 (addr (u64At m (a.view+112)))).advancePC
  have p44 : At e s44 44 := (p43.write (d := 13) (by decide) _).next
  have w43 := readWordStep (i := ⟨43,by decide⟩) ha p43 (reg := 13) (off := 112) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s45 := (put s44 14 (get s44 14 + get s44 13)).advancePC
  have p45 : At e s45 45 := (p44.write (d := 14) (by decide) _).next
  have w44 := quietStep (i := ⟨44,by decide⟩) ha p44.frame p44.pc rfl rfl
    (show eval a.preset e.prog 44 s44 = s45 from addRegStep ..) ⟨rfl,rfl⟩
  let s46 := (put s45 13 (get s45 14)).advancePC
  have p46 : At e s46 46 := (p45.write (d := 13) (by decide) _).next
  have w45 := quietStep (i := ⟨45,by decide⟩) ha p45.frame p45.pc rfl rfl
    (show eval a.preset e.prog 45 s45 = s46 from regCopy _ _ 13 14) ⟨rfl,rfl⟩
  let s47 := (put s46 14 (get s46 14 <<< 1)).advancePC
  have p47 : At e s47 47 := (p46.write (d := 14) (by decide) _).next
  have w46 := quietStep (i := ⟨46,by decide⟩) ha p46.frame p46.pc rfl rfl
    (show eval a.preset e.prog 46 s46 = s47 from rfl) ⟨rfl,rfl⟩
  let s48 := (put s47 14 (get s47 14 + get s47 13)).advancePC
  have p48 : At e s48 48 := (p47.write (d := 14) (by decide) _).next
  have w47 := quietStep (i := ⟨47,by decide⟩) ha p47.frame p47.pc rfl rfl
    (show eval a.preset e.prog 47 s47 = s48 from addRegStep ..) ⟨rfl,rfl⟩
  let s49 := (put s48 14 (get s48 14 <<< 2)).advancePC
  have p49 : At e s49 49 := (p48.write (d := 14) (by decide) _).next
  have w48 := quietStep (i := ⟨48,by decide⟩) ha p48.frame p48.pc rfl rfl
    (show eval a.preset e.prog 48 s48 = s49 from rfl) ⟨rfl,rfl⟩
  let s50 := (put s49 12 (get s49 12 - get s49 14)).advancePC
  have p50 : At e s50 50 := (p49.write (d := 12) (by decide) _).next
  have w49 := quietStep (i := ⟨49,by decide⟩) ha p49.frame p49.pc rfl rfl
    (show eval a.preset e.prog 49 s49 = s50 from subRegStep ..) ⟨rfl,rfl⟩
  let s51 := (put s50 10 (get s50 10 ||| get s50 12)).advancePC
  have p51 : At e s51 51 := (p50.write (d := 10) (by decide) _).next
  have w50 := quietStep (i := ⟨50,by decide⟩) ha p50.frame p50.pc rfl rfl
    (show eval a.preset e.prog 50 s50 = s51 from regOr _ _ 10 12) ⟨rfl,rfl⟩
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w38 w39) w40) w41) w42) w43) w44) w45) w46) w47) w48) w49) w50)
  refine ⟨s51,p51,?_,all⟩
  · skip
    simp (config := {decide := true}) only [getPutSame,getPutOther,getNext,s39,s40,s41,s42,s43,s44,s45,s46,s47,s48,s49,s50,s51,hi,test4,difference,field,SeenSize.ethRead_eq,scale,BitVec.ofNat_add,BitVec.add_assoc] <;> rfl

end Lantern.Proofs.ARM64.lantern_parent_room
