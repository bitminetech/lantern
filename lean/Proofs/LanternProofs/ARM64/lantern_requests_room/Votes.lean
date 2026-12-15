import LanternProofs.ARM64.lantern_requests_room.Consolidations

namespace Lantern.Proofs.ARM64.lantern_requests_room

open Arm64 Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.RequestsRoom Lantern.Models
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision (Word)

set_option maxRecDepth 4096
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

open Lantern.Proofs.RequestsRoom

set_option maxHeartbeats 4000000

def votesTrace (e : Env) (a : Args) :=
  [readEvent e 40 (a.view+56),
   readEvent e 41 (a.view+72),
   quietEvent e 42,
   quietEvent e 43,
   readEvent e 44 (a.view+64),
   quietEvent e 45,
   quietEvent e 46,
   quietEvent e 47,
   quietEvent e 48,
   quietEvent e 49,
   quietEvent e 50,
   quietEvent e 51]

theorem doVotes {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) {s40 : State}
    (p40 : At e s40 40)
    (hi : get s40 10 = test3 m a) :
    ∃ t, At e t 52 ∧
      get t 10 = addr (Lantern.Reference.RequestsRoom.ref m a) ∧
      Fragment e s40 t (votesTrace e a) := by
  let s41 := (put s40 13 (addr (u64At m (a.view+56)))).advancePC
  have p41 : At e s41 41 := (p40.write (d := 13) (by decide) _).next
  have w40 := readWordStep (i := ⟨40,by decide⟩) ha p40 (reg := 13) (off := 56) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s42 := (put s41 12 (addr (u64At m (a.view+72)))).advancePC
  have p42 : At e s42 42 := (p41.write (d := 12) (by decide) _).next
  have w41 := readWordStep (i := ⟨41,by decide⟩) ha p41 (reg := 12) (off := 72) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s43 := (put s42 12 (get s42 12 - get s42 13)).advancePC
  have p43 : At e s43 43 := (p42.write (d := 12) (by decide) _).next
  have w42 := quietStep (i := ⟨42,by decide⟩) ha p42.frame p42.pc rfl rfl
    (show eval a.preset e.prog 42 s42 = s43 from subRegStep ..) ⟨rfl,rfl⟩
  let s44 := (put s43 12 (get s43 12 >>> 3)).advancePC
  have p44 : At e s44 44 := (p43.write (d := 12) (by decide) _).next
  have w43 := quietStep (i := ⟨43,by decide⟩) ha p43.frame p43.pc rfl rfl
    (show eval a.preset e.prog 43 s43 = s44 from rfl) ⟨rfl,rfl⟩
  let s45 := (put s44 14 (addr (u64At m (a.view+64)))).advancePC
  have p45 : At e s45 45 := (p44.write (d := 14) (by decide) _).next
  have w44 := readWordStep (i := ⟨44,by decide⟩) ha p44 (reg := 14) (off := 64) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s46 := (put s45 14 (get s45 14 + 1)).advancePC
  have p46 : At e s46 46 := (p45.write (d := 14) (by decide) _).next
  have w45 := quietStep (i := ⟨45,by decide⟩) ha p45.frame p45.pc rfl rfl
    (show eval a.preset e.prog 45 s45 = s46 from increase _ _ 14 1) ⟨rfl,rfl⟩
  let s47 := (put s46 13 (get s46 14)).advancePC
  have p47 : At e s47 47 := (p46.write (d := 13) (by decide) _).next
  have w46 := quietStep (i := ⟨46,by decide⟩) ha p46.frame p46.pc rfl rfl
    (show eval a.preset e.prog 46 s46 = s47 from regCopy _ _ 13 14) ⟨rfl,rfl⟩
  let s48 := (put s47 14 (get s47 14 <<< 3)).advancePC
  have p48 : At e s48 48 := (p47.write (d := 14) (by decide) _).next
  have w47 := quietStep (i := ⟨47,by decide⟩) ha p47.frame p47.pc rfl rfl
    (show eval a.preset e.prog 47 s47 = s48 from rfl) ⟨rfl,rfl⟩
  let s49 := (put s48 14 (get s48 14 + get s48 13)).advancePC
  have p49 : At e s49 49 := (p48.write (d := 14) (by decide) _).next
  have w48 := quietStep (i := ⟨48,by decide⟩) ha p48.frame p48.pc rfl rfl
    (show eval a.preset e.prog 48 s48 = s49 from addRegStep ..) ⟨rfl,rfl⟩
  let s50 := (put s49 12 (get s49 12 - get s49 14)).advancePC
  have p50 : At e s50 50 := (p49.write (d := 12) (by decide) _).next
  have w49 := quietStep (i := ⟨49,by decide⟩) ha p49.frame p49.pc rfl rfl
    (show eval a.preset e.prog 49 s49 = s50 from subRegStep ..) ⟨rfl,rfl⟩
  let s51 := (put s50 10 (get s50 10 ||| get s50 12)).advancePC
  have p51 : At e s51 51 := (p50.write (d := 10) (by decide) _).next
  have w50 := quietStep (i := ⟨50,by decide⟩) ha p50.frame p50.pc rfl rfl
    (show eval a.preset e.prog 50 s50 = s51 from regOr _ _ 10 12) ⟨rfl,rfl⟩
  let s52 := (put s51 10 (get s51 10 >>> 63)).advancePC
  have p52 : At e s52 52 := (p51.write (d := 10) (by decide) _).next
  have w51 := quietStep (i := ⟨51,by decide⟩) ha p51.frame p51.pc rfl rfl
    (show eval a.preset e.prog 51 s51 = s52 from rfl) ⟨rfl,rfl⟩
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w40 w41) w42) w43) w44) w45) w46) w47) w48) w49) w50) w51)
  refine ⟨s52,p52,?_,all⟩
  · rw [← status he]
    simp (config := {decide := true}) only [getPutSame,getPutOther,getNext,s41,s42,s43,s44,s45,s46,s47,s48,s49,s50,s51,s52,hi,test4,difference,field,SeenSize.ethRead_eq,scale,BitVec.ofNat_add,BitVec.add_assoc] <;> rfl

end Lantern.Proofs.ARM64.lantern_requests_room
