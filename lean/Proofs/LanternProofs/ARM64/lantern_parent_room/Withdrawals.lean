import LanternProofs.ARM64.lantern_parent_room.Deposits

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

def withdrawalsTrace (e : Env) (a : Args) :=
  [readEvent e 16 (a.view+16),
   readEvent e 17 (a.view+32),
   quietEvent e 18,
   quietEvent e 19,
   readEvent e 20 (a.view+24),
   readEvent e 21 (a.view+96),
   quietEvent e 22,
   quietEvent e 23,
   quietEvent e 24,
   quietEvent e 25,
   quietEvent e 26,
   quietEvent e 27]

theorem doWithdrawals {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) {s16 : State}
    (p16 : At e s16 16)
    (hi : get s16 10 = test1 m a) :
    ∃ t, At e t 28 ∧
      get t 10 = test2 m a ∧
      Fragment e s16 t (withdrawalsTrace e a) := by
  let s17 := (put s16 13 (addr (u64At m (a.view+16)))).advancePC
  have p17 : At e s17 17 := (p16.write (d := 13) (by decide) _).next
  have w16 := readWordStep (i := ⟨16,by decide⟩) ha p16 (reg := 13) (off := 16) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s18 := (put s17 12 (addr (u64At m (a.view+32)))).advancePC
  have p18 : At e s18 18 := (p17.write (d := 12) (by decide) _).next
  have w17 := readWordStep (i := ⟨17,by decide⟩) ha p17 (reg := 12) (off := 32) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s19 := (put s18 12 (get s18 12 - get s18 13)).advancePC
  have p19 : At e s19 19 := (p18.write (d := 12) (by decide) _).next
  have w18 := quietStep (i := ⟨18,by decide⟩) ha p18.frame p18.pc rfl rfl
    (show eval a.preset e.prog 18 s18 = s19 from subRegStep ..) ⟨rfl,rfl⟩
  let s20 := (put s19 12 (get s19 12 >>> 3)).advancePC
  have p20 : At e s20 20 := (p19.write (d := 12) (by decide) _).next
  have w19 := quietStep (i := ⟨19,by decide⟩) ha p19.frame p19.pc rfl rfl
    (show eval a.preset e.prog 19 s19 = s20 from rfl) ⟨rfl,rfl⟩
  let s21 := (put s20 14 (addr (u64At m (a.view+24)))).advancePC
  have p21 : At e s21 21 := (p20.write (d := 14) (by decide) _).next
  have w20 := readWordStep (i := ⟨20,by decide⟩) ha p20 (reg := 14) (off := 24) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s22 := (put s21 13 (addr (u64At m (a.view+96)))).advancePC
  have p22 : At e s22 22 := (p21.write (d := 13) (by decide) _).next
  have w21 := readWordStep (i := ⟨21,by decide⟩) ha p21 (reg := 13) (off := 96) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s23 := (put s22 14 (get s22 14 + get s22 13)).advancePC
  have p23 : At e s23 23 := (p22.write (d := 14) (by decide) _).next
  have w22 := quietStep (i := ⟨22,by decide⟩) ha p22.frame p22.pc rfl rfl
    (show eval a.preset e.prog 22 s22 = s23 from addRegStep ..) ⟨rfl,rfl⟩
  let s24 := (put s23 13 (get s23 14)).advancePC
  have p24 : At e s24 24 := (p23.write (d := 13) (by decide) _).next
  have w23 := quietStep (i := ⟨23,by decide⟩) ha p23.frame p23.pc rfl rfl
    (show eval a.preset e.prog 23 s23 = s24 from regCopy _ _ 13 14) ⟨rfl,rfl⟩
  let s25 := (put s24 14 (get s24 14 <<< 1)).advancePC
  have p25 : At e s25 25 := (p24.write (d := 14) (by decide) _).next
  have w24 := quietStep (i := ⟨24,by decide⟩) ha p24.frame p24.pc rfl rfl
    (show eval a.preset e.prog 24 s24 = s25 from rfl) ⟨rfl,rfl⟩
  let s26 := (put s25 14 (get s25 14 + get s25 13)).advancePC
  have p26 : At e s26 26 := (p25.write (d := 14) (by decide) _).next
  have w25 := quietStep (i := ⟨25,by decide⟩) ha p25.frame p25.pc rfl rfl
    (show eval a.preset e.prog 25 s25 = s26 from addRegStep ..) ⟨rfl,rfl⟩
  let s27 := (put s26 12 (get s26 12 - get s26 14)).advancePC
  have p27 : At e s27 27 := (p26.write (d := 12) (by decide) _).next
  have w26 := quietStep (i := ⟨26,by decide⟩) ha p26.frame p26.pc rfl rfl
    (show eval a.preset e.prog 26 s26 = s27 from subRegStep ..) ⟨rfl,rfl⟩
  let s28 := (put s27 10 (get s27 10 ||| get s27 12)).advancePC
  have p28 : At e s28 28 := (p27.write (d := 10) (by decide) _).next
  have w27 := quietStep (i := ⟨27,by decide⟩) ha p27.frame p27.pc rfl rfl
    (show eval a.preset e.prog 27 s27 = s28 from regOr _ _ 10 12) ⟨rfl,rfl⟩
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w16 w17) w18) w19) w20) w21) w22) w23) w24) w25) w26) w27)
  refine ⟨s28,p28,?_,all⟩
  · skip
    simp (config := {decide := true}) only [getPutSame,getPutOther,getNext,s17,s18,s19,s20,s21,s22,s23,s24,s25,s26,s27,s28,hi,test2,difference,field,SeenSize.ethRead_eq,scale,BitVec.ofNat_add,BitVec.add_assoc] <;> rfl

end Lantern.Proofs.ARM64.lantern_parent_room
