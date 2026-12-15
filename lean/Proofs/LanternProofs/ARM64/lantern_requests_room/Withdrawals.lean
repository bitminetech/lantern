import LanternProofs.ARM64.lantern_requests_room.Deposits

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

def withdrawalsTrace (e : Env) (a : Args) :=
  [readEvent e 18 (a.view+16),
   readEvent e 19 (a.view+32),
   quietEvent e 20,
   quietEvent e 21,
   readEvent e 22 (a.view+24),
   readEvent e 23 (a.view+88),
   quietEvent e 24,
   quietEvent e 25,
   quietEvent e 26,
   quietEvent e 27,
   quietEvent e 28,
   quietEvent e 29]

theorem doWithdrawals {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) {s18 : State}
    (p18 : At e s18 18)
    (hi : get s18 10 = test1 m a) :
    ∃ t, At e t 30 ∧
      get t 10 = test2 m a ∧
      Fragment e s18 t (withdrawalsTrace e a) := by
  let s19 := (put s18 13 (addr (u64At m (a.view+16)))).advancePC
  have p19 : At e s19 19 := (p18.write (d := 13) (by decide) _).next
  have w18 := readWordStep (i := ⟨18,by decide⟩) ha p18 (reg := 13) (off := 16) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s20 := (put s19 12 (addr (u64At m (a.view+32)))).advancePC
  have p20 : At e s20 20 := (p19.write (d := 12) (by decide) _).next
  have w19 := readWordStep (i := ⟨19,by decide⟩) ha p19 (reg := 12) (off := 32) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s21 := (put s20 12 (get s20 12 - get s20 13)).advancePC
  have p21 : At e s21 21 := (p20.write (d := 12) (by decide) _).next
  have w20 := quietStep (i := ⟨20,by decide⟩) ha p20.frame p20.pc rfl rfl
    (show eval a.preset e.prog 20 s20 = s21 from subRegStep ..) ⟨rfl,rfl⟩
  let s22 := (put s21 12 (get s21 12 >>> 3)).advancePC
  have p22 : At e s22 22 := (p21.write (d := 12) (by decide) _).next
  have w21 := quietStep (i := ⟨21,by decide⟩) ha p21.frame p21.pc rfl rfl
    (show eval a.preset e.prog 21 s21 = s22 from rfl) ⟨rfl,rfl⟩
  let s23 := (put s22 14 (addr (u64At m (a.view+24)))).advancePC
  have p23 : At e s23 23 := (p22.write (d := 14) (by decide) _).next
  have w22 := readWordStep (i := ⟨22,by decide⟩) ha p22 (reg := 14) (off := 24) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s24 := (put s23 13 (addr (u64At m (a.view+88)))).advancePC
  have p24 : At e s24 24 := (p23.write (d := 13) (by decide) _).next
  have w23 := readWordStep (i := ⟨23,by decide⟩) ha p23 (reg := 13) (off := 88) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s25 := (put s24 14 (get s24 14 + get s24 13)).advancePC
  have p25 : At e s25 25 := (p24.write (d := 14) (by decide) _).next
  have w24 := quietStep (i := ⟨24,by decide⟩) ha p24.frame p24.pc rfl rfl
    (show eval a.preset e.prog 24 s24 = s25 from addRegStep ..) ⟨rfl,rfl⟩
  let s26 := (put s25 13 (get s25 14)).advancePC
  have p26 : At e s26 26 := (p25.write (d := 13) (by decide) _).next
  have w25 := quietStep (i := ⟨25,by decide⟩) ha p25.frame p25.pc rfl rfl
    (show eval a.preset e.prog 25 s25 = s26 from regCopy _ _ 13 14) ⟨rfl,rfl⟩
  let s27 := (put s26 14 (get s26 14 <<< 1)).advancePC
  have p27 : At e s27 27 := (p26.write (d := 14) (by decide) _).next
  have w26 := quietStep (i := ⟨26,by decide⟩) ha p26.frame p26.pc rfl rfl
    (show eval a.preset e.prog 26 s26 = s27 from rfl) ⟨rfl,rfl⟩
  let s28 := (put s27 14 (get s27 14 + get s27 13)).advancePC
  have p28 : At e s28 28 := (p27.write (d := 14) (by decide) _).next
  have w27 := quietStep (i := ⟨27,by decide⟩) ha p27.frame p27.pc rfl rfl
    (show eval a.preset e.prog 27 s27 = s28 from addRegStep ..) ⟨rfl,rfl⟩
  let s29 := (put s28 12 (get s28 12 - get s28 14)).advancePC
  have p29 : At e s29 29 := (p28.write (d := 12) (by decide) _).next
  have w28 := quietStep (i := ⟨28,by decide⟩) ha p28.frame p28.pc rfl rfl
    (show eval a.preset e.prog 28 s28 = s29 from subRegStep ..) ⟨rfl,rfl⟩
  let s30 := (put s29 10 (get s29 10 ||| get s29 12)).advancePC
  have p30 : At e s30 30 := (p29.write (d := 10) (by decide) _).next
  have w29 := quietStep (i := ⟨29,by decide⟩) ha p29.frame p29.pc rfl rfl
    (show eval a.preset e.prog 29 s29 = s30 from regOr _ _ 10 12) ⟨rfl,rfl⟩
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w18 w19) w20) w21) w22) w23) w24) w25) w26) w27) w28) w29)
  refine ⟨s30,p30,?_,all⟩
  · skip
    simp (config := {decide := true}) only [getPutSame,getPutOther,getNext,s19,s20,s21,s22,s23,s24,s25,s26,s27,s28,s29,s30,hi,test2,difference,field,SeenSize.ethRead_eq,scale,BitVec.ofNat_add,BitVec.add_assoc] <;> rfl

end Lantern.Proofs.ARM64.lantern_requests_room
