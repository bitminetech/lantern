import LanternProofs.ARM64.lantern_validator_room.Current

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

def inactivityTrace (e : Env) (a : Args) :=
  [readEvent e 44 (a.view+96),
   readEvent e 45 (a.view+112),
   quietEvent e 46,
   quietEvent e 47,
   readEvent e 48 (a.view+104),
   quietEvent e 49,
   quietEvent e 50,
   quietEvent e 51,
   quietEvent e 52,
   quietEvent e 53,
   quietEvent e 54,
   quietEvent e 55,
   quietEvent e 56]

theorem doInactivity {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) {s44 : State}
    (p44 : At e s44 44)
    (hi : get s44 10 = test4 m a) :
    ∃ t, At e t 57 ∧
      get t 10 = addr (Lantern.Reference.ValidatorRoom.ref m a) ∧
      Fragment e s44 t (inactivityTrace e a) := by
  let s45 := (put s44 13 (addr (u64At m (a.view+96)))).advancePC
  have p45 : At e s45 45 := (p44.write (d := 13) (by decide) _).next
  have w44 := readWordStep (i := ⟨44,by decide⟩) ha p44 (reg := 13) (off := 96) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s46 := (put s45 12 (addr (u64At m (a.view+112)))).advancePC
  have p46 : At e s46 46 := (p45.write (d := 12) (by decide) _).next
  have w45 := readWordStep (i := ⟨45,by decide⟩) ha p45 (reg := 12) (off := 112) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s47 := (put s46 12 (get s46 12 - get s46 13)).advancePC
  have p47 : At e s47 47 := (p46.write (d := 12) (by decide) _).next
  have w46 := quietStep (i := ⟨46,by decide⟩) ha p46.frame p46.pc rfl rfl
    (show eval a.preset e.prog 46 s46 = s47 from subRegStep ..) ⟨rfl,rfl⟩
  let s48 := (put s47 12 (get s47 12 >>> 3)).advancePC
  have p48 : At e s48 48 := (p47.write (d := 12) (by decide) _).next
  have w47 := quietStep (i := ⟨47,by decide⟩) ha p47.frame p47.pc rfl rfl
    (show eval a.preset e.prog 47 s47 = s48 from rfl) ⟨rfl,rfl⟩
  let s49 := (put s48 13 (addr (u64At m (a.view+104)))).advancePC
  have p49 : At e s49 49 := (p48.write (d := 13) (by decide) _).next
  have w48 := readWordStep (i := ⟨48,by decide⟩) ha p48 (reg := 13) (off := 104) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s50 := (put s49 12 (get s49 12 - get s49 13)).advancePC
  have p50 : At e s50 50 := (p49.write (d := 12) (by decide) _).next
  have w49 := quietStep (i := ⟨49,by decide⟩) ha p49.frame p49.pc rfl rfl
    (show eval a.preset e.prog 49 s49 = s50 from subRegStep ..) ⟨rfl,rfl⟩
  let s51 := (put s50 13 (get s50 10)).advancePC
  have p51 : At e s51 51 := (p50.write (d := 13) (by decide) _).next
  have w50 := quietStep (i := ⟨50,by decide⟩) ha p50.frame p50.pc rfl rfl
    (show eval a.preset e.prog 50 s50 = s51 from regCopy _ _ 13 10) ⟨rfl,rfl⟩
  let s52 := (put s51 13 (get s51 13 - get s51 12)).advancePC
  have p52 : At e s52 52 := (p51.write (d := 13) (by decide) _).next
  have w51 := quietStep (i := ⟨51,by decide⟩) ha p51.frame p51.pc rfl rfl
    (show eval a.preset e.prog 51 s51 = s52 from subRegStep ..) ⟨rfl,rfl⟩
  let s53 := (put s52 12 (get s52 12 ||| get s52 13)).advancePC
  have p53 : At e s53 53 := (p52.write (d := 12) (by decide) _).next
  have w52 := quietStep (i := ⟨52,by decide⟩) ha p52.frame p52.pc rfl rfl
    (show eval a.preset e.prog 52 s52 = s53 from regOr _ _ 12 13) ⟨rfl,rfl⟩
  let s54 := (put s53 12 (get s53 12 >>> 63)).advancePC
  have p54 : At e s54 54 := (p53.write (d := 12) (by decide) _).next
  have w53 := quietStep (i := ⟨53,by decide⟩) ha p53.frame p53.pc rfl rfl
    (show eval a.preset e.prog 53 s53 = s54 from rfl) ⟨rfl,rfl⟩
  let s55 := (put s54 12 (get s54 12 - 1)).advancePC
  have p55 : At e s55 55 := (p54.write (d := 12) (by decide) _).next
  have w54 := quietStep (i := ⟨54,by decide⟩) ha p54.frame p54.pc rfl rfl
    (show eval a.preset e.prog 54 s54 = s55 from decrease _ _ 12) ⟨rfl,rfl⟩
  let s56 := (put s55 13 (get s55 13 &&& get s55 12)).advancePC
  have p56 : At e s56 56 := (p55.write (d := 13) (by decide) _).next
  have w55 := quietStep (i := ⟨55,by decide⟩) ha p55.frame p55.pc rfl rfl
    (show eval a.preset e.prog 55 s55 = s56 from regAnd _ _ 13 12) ⟨rfl,rfl⟩
  let s57 := (put s56 10 (get s56 10 - get s56 13)).advancePC
  have p57 : At e s57 57 := (p56.write (d := 10) (by decide) _).next
  have w56 := quietStep (i := ⟨56,by decide⟩) ha p56.frame p56.pc rfl rfl
    (show eval a.preset e.prog 56 s56 = s57 from subRegStep ..) ⟨rfl,rfl⟩
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w44 w45) w46) w47) w48) w49) w50) w51) w52) w53) w54) w55) w56)
  refine ⟨s57,p57,?_,all⟩
  · rw [← answer he,show ∀ v : Lantern.Reference.Address, addr v.toNat = v from fun _ => BitVec.ofNat_toNat ..]
    simp (config := {decide := true}) only [getPutSame,getPutOther,getNext,s45,s46,s47,s48,s49,s50,s51,s52,s53,s54,s55,s56,s57,hi,test5,choose,space,field,SeenSize.ethRead_eq,BitVec.ushiftRight_zero] <;> rfl

end Lantern.Proofs.ARM64.lantern_validator_room
