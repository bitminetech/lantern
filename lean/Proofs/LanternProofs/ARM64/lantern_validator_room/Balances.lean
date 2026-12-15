import LanternProofs.ARM64.lantern_validator_room.Validators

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

def balancesTrace (e : Env) (a : Args) :=
  [readEvent e 7 (a.view+24),
   readEvent e 8 (a.view+40),
   quietEvent e 9,
   quietEvent e 10,
   readEvent e 11 (a.view+32),
   quietEvent e 12,
   quietEvent e 13,
   quietEvent e 14,
   quietEvent e 15,
   quietEvent e 16,
   quietEvent e 17,
   quietEvent e 18,
   quietEvent e 19]

theorem doBalances {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) {s7 : State}
    (p7 : At e s7 7)
    (hi : get s7 10 = test1 m a) :
    ∃ t, At e t 20 ∧
      get t 10 = test2 m a ∧
      Fragment e s7 t (balancesTrace e a) := by
  let s8 := (put s7 13 (addr (u64At m (a.view+24)))).advancePC
  have p8 : At e s8 8 := (p7.write (d := 13) (by decide) _).next
  have w7 := readWordStep (i := ⟨7,by decide⟩) ha p7 (reg := 13) (off := 24) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s9 := (put s8 12 (addr (u64At m (a.view+40)))).advancePC
  have p9 : At e s9 9 := (p8.write (d := 12) (by decide) _).next
  have w8 := readWordStep (i := ⟨8,by decide⟩) ha p8 (reg := 12) (off := 40) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s10 := (put s9 12 (get s9 12 - get s9 13)).advancePC
  have p10 : At e s10 10 := (p9.write (d := 12) (by decide) _).next
  have w9 := quietStep (i := ⟨9,by decide⟩) ha p9.frame p9.pc rfl rfl
    (show eval a.preset e.prog 9 s9 = s10 from subRegStep ..) ⟨rfl,rfl⟩
  let s11 := (put s10 12 (get s10 12 >>> 3)).advancePC
  have p11 : At e s11 11 := (p10.write (d := 12) (by decide) _).next
  have w10 := quietStep (i := ⟨10,by decide⟩) ha p10.frame p10.pc rfl rfl
    (show eval a.preset e.prog 10 s10 = s11 from rfl) ⟨rfl,rfl⟩
  let s12 := (put s11 13 (addr (u64At m (a.view+32)))).advancePC
  have p12 : At e s12 12 := (p11.write (d := 13) (by decide) _).next
  have w11 := readWordStep (i := ⟨11,by decide⟩) ha p11 (reg := 13) (off := 32) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s13 := (put s12 12 (get s12 12 - get s12 13)).advancePC
  have p13 : At e s13 13 := (p12.write (d := 12) (by decide) _).next
  have w12 := quietStep (i := ⟨12,by decide⟩) ha p12.frame p12.pc rfl rfl
    (show eval a.preset e.prog 12 s12 = s13 from subRegStep ..) ⟨rfl,rfl⟩
  let s14 := (put s13 13 (get s13 10)).advancePC
  have p14 : At e s14 14 := (p13.write (d := 13) (by decide) _).next
  have w13 := quietStep (i := ⟨13,by decide⟩) ha p13.frame p13.pc rfl rfl
    (show eval a.preset e.prog 13 s13 = s14 from regCopy _ _ 13 10) ⟨rfl,rfl⟩
  let s15 := (put s14 13 (get s14 13 - get s14 12)).advancePC
  have p15 : At e s15 15 := (p14.write (d := 13) (by decide) _).next
  have w14 := quietStep (i := ⟨14,by decide⟩) ha p14.frame p14.pc rfl rfl
    (show eval a.preset e.prog 14 s14 = s15 from subRegStep ..) ⟨rfl,rfl⟩
  let s16 := (put s15 12 (get s15 12 ||| get s15 13)).advancePC
  have p16 : At e s16 16 := (p15.write (d := 12) (by decide) _).next
  have w15 := quietStep (i := ⟨15,by decide⟩) ha p15.frame p15.pc rfl rfl
    (show eval a.preset e.prog 15 s15 = s16 from regOr _ _ 12 13) ⟨rfl,rfl⟩
  let s17 := (put s16 12 (get s16 12 >>> 63)).advancePC
  have p17 : At e s17 17 := (p16.write (d := 12) (by decide) _).next
  have w16 := quietStep (i := ⟨16,by decide⟩) ha p16.frame p16.pc rfl rfl
    (show eval a.preset e.prog 16 s16 = s17 from rfl) ⟨rfl,rfl⟩
  let s18 := (put s17 12 (get s17 12 - 1)).advancePC
  have p18 : At e s18 18 := (p17.write (d := 12) (by decide) _).next
  have w17 := quietStep (i := ⟨17,by decide⟩) ha p17.frame p17.pc rfl rfl
    (show eval a.preset e.prog 17 s17 = s18 from decrease _ _ 12) ⟨rfl,rfl⟩
  let s19 := (put s18 13 (get s18 13 &&& get s18 12)).advancePC
  have p19 : At e s19 19 := (p18.write (d := 13) (by decide) _).next
  have w18 := quietStep (i := ⟨18,by decide⟩) ha p18.frame p18.pc rfl rfl
    (show eval a.preset e.prog 18 s18 = s19 from regAnd _ _ 13 12) ⟨rfl,rfl⟩
  let s20 := (put s19 10 (get s19 10 - get s19 13)).advancePC
  have p20 : At e s20 20 := (p19.write (d := 10) (by decide) _).next
  have w19 := quietStep (i := ⟨19,by decide⟩) ha p19.frame p19.pc rfl rfl
    (show eval a.preset e.prog 19 s19 = s20 from subRegStep ..) ⟨rfl,rfl⟩
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w7 w8) w9) w10) w11) w12) w13) w14) w15) w16) w17) w18) w19)
  refine ⟨s20,p20,?_,all⟩
  · skip
    simp (config := {decide := true}) only [getPutSame,getPutOther,getNext,s8,s9,s10,s11,s12,s13,s14,s15,s16,s17,s18,s19,s20,hi,test2,choose,space,field,SeenSize.ethRead_eq,BitVec.ushiftRight_zero] <;> rfl

end Lantern.Proofs.ARM64.lantern_validator_room
