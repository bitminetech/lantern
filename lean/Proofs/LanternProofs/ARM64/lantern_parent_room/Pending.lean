import LanternProofs.ARM64.lantern_parent_room.Builders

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

def pendingTrace (e : Env) (a : Args) :=
  [readEvent e 51 (a.view+64),
   readEvent e 52 (a.view+80),
   quietEvent e 53,
   quietEvent e 54,
   readEvent e 55 (a.view+72),
   quietEvent e 56,
   quietEvent e 57,
   quietEvent e 58,
   quietEvent e 59,
   quietEvent e 60,
   quietEvent e 61,
   quietEvent e 62]

theorem doPending {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) {s51 : State}
    (p51 : At e s51 51)
    (hi : get s51 10 = test4 m a) :
    ∃ t, At e t 63 ∧
      get t 10 = addr (Lantern.Reference.ParentRoom.ref m a) ∧
      Fragment e s51 t (pendingTrace e a) := by
  let s52 := (put s51 13 (addr (u64At m (a.view+64)))).advancePC
  have p52 : At e s52 52 := (p51.write (d := 13) (by decide) _).next
  have w51 := readWordStep (i := ⟨51,by decide⟩) ha p51 (reg := 13) (off := 64) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s53 := (put s52 12 (addr (u64At m (a.view+80)))).advancePC
  have p53 : At e s53 53 := (p52.write (d := 12) (by decide) _).next
  have w52 := readWordStep (i := ⟨52,by decide⟩) ha p52 (reg := 12) (off := 80) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s54 := (put s53 12 (get s53 12 - get s53 13)).advancePC
  have p54 : At e s54 54 := (p53.write (d := 12) (by decide) _).next
  have w53 := quietStep (i := ⟨53,by decide⟩) ha p53.frame p53.pc rfl rfl
    (show eval a.preset e.prog 53 s53 = s54 from subRegStep ..) ⟨rfl,rfl⟩
  let s55 := (put s54 12 (get s54 12 >>> 3)).advancePC
  have p55 : At e s55 55 := (p54.write (d := 12) (by decide) _).next
  have w54 := quietStep (i := ⟨54,by decide⟩) ha p54.frame p54.pc rfl rfl
    (show eval a.preset e.prog 54 s54 = s55 from rfl) ⟨rfl,rfl⟩
  let s56 := (put s55 14 (addr (u64At m (a.view+72)))).advancePC
  have p56 : At e s56 56 := (p55.write (d := 14) (by decide) _).next
  have w55 := readWordStep (i := ⟨55,by decide⟩) ha p55 (reg := 14) (off := 72) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s57 := (put s56 14 (get s56 14 + 1)).advancePC
  have p57 : At e s57 57 := (p56.write (d := 14) (by decide) _).next
  have w56 := quietStep (i := ⟨56,by decide⟩) ha p56.frame p56.pc rfl rfl
    (show eval a.preset e.prog 56 s56 = s57 from increase _ _ 14 1) ⟨rfl,rfl⟩
  let s58 := (put s57 13 (get s57 14)).advancePC
  have p58 : At e s58 58 := (p57.write (d := 13) (by decide) _).next
  have w57 := quietStep (i := ⟨57,by decide⟩) ha p57.frame p57.pc rfl rfl
    (show eval a.preset e.prog 57 s57 = s58 from regCopy _ _ 13 14) ⟨rfl,rfl⟩
  let s59 := (put s58 14 (get s58 14 <<< 2)).advancePC
  have p59 : At e s59 59 := (p58.write (d := 14) (by decide) _).next
  have w58 := quietStep (i := ⟨58,by decide⟩) ha p58.frame p58.pc rfl rfl
    (show eval a.preset e.prog 58 s58 = s59 from rfl) ⟨rfl,rfl⟩
  let s60 := (put s59 14 (get s59 14 + get s59 13)).advancePC
  have p60 : At e s60 60 := (p59.write (d := 14) (by decide) _).next
  have w59 := quietStep (i := ⟨59,by decide⟩) ha p59.frame p59.pc rfl rfl
    (show eval a.preset e.prog 59 s59 = s60 from addRegStep ..) ⟨rfl,rfl⟩
  let s61 := (put s60 12 (get s60 12 - get s60 14)).advancePC
  have p61 : At e s61 61 := (p60.write (d := 12) (by decide) _).next
  have w60 := quietStep (i := ⟨60,by decide⟩) ha p60.frame p60.pc rfl rfl
    (show eval a.preset e.prog 60 s60 = s61 from subRegStep ..) ⟨rfl,rfl⟩
  let s62 := (put s61 10 (get s61 10 ||| get s61 12)).advancePC
  have p62 : At e s62 62 := (p61.write (d := 10) (by decide) _).next
  have w61 := quietStep (i := ⟨61,by decide⟩) ha p61.frame p61.pc rfl rfl
    (show eval a.preset e.prog 61 s61 = s62 from regOr _ _ 10 12) ⟨rfl,rfl⟩
  let s63 := (put s62 10 (get s62 10 >>> 63)).advancePC
  have p63 : At e s63 63 := (p62.write (d := 10) (by decide) _).next
  have w62 := quietStep (i := ⟨62,by decide⟩) ha p62.frame p62.pc rfl rfl
    (show eval a.preset e.prog 62 s62 = s63 from rfl) ⟨rfl,rfl⟩
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w51 w52) w53) w54) w55) w56) w57) w58) w59) w60) w61) w62)
  refine ⟨s63,p63,?_,all⟩
  · rw [← status he]
    simp (config := {decide := true}) only [getPutSame,getPutOther,getNext,s52,s53,s54,s55,s56,s57,s58,s59,s60,s61,s62,s63,hi,test5,difference,field,SeenSize.ethRead_eq,scale,BitVec.ofNat_add,BitVec.add_assoc] <;> rfl

end Lantern.Proofs.ARM64.lantern_parent_room
