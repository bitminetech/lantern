import LanternProofs.ARM64.lantern_block_scratch.Sizes

namespace Lantern.Proofs.ARM64.lantern_block_scratch

open Arm64 Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.BlockScratch Lantern.Models
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision (Word)

set_option maxRecDepth 4096
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

open Lantern.Proofs.BlockScratch

set_option maxHeartbeats 4000000

def attestTrace (e : Env) (_a : Args) :=
  [quietEvent e 10,
   quietEvent e 11,
   quietEvent e 12,
   quietEvent e 13,
   quietEvent e 14,
   quietEvent e 15,
   quietEvent e 16,
   quietEvent e 17,
   quietEvent e 18,
   quietEvent e 19,
   quietEvent e 20,
   quietEvent e 21,
   quietEvent e 22,
   quietEvent e 23]

theorem doAttest {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (_he : Entry m a) (ha : admitted e m a) {s10 : State}
    (p10 : At e s10 10)
    (hi : get s10 10 = ((((addr (field m a 0) <<< 3) <<< 2) + (addr (field m a 0) <<< 3)) <<< 1) + addr (field m a 8))
    (hb : get s10 12 = (addr (field m a 0) <<< 3) + addr (field m a 16)) :
    ∃ t, At e t 24 ∧
      get t 10 = test1 m a ∧
      Fragment e s10 t (attestTrace e a) := by
  let s11 := (put s10 13 (get s10 12)).advancePC
  have p11 : At e s11 11 := (p10.write (d := 13) (by decide) _).next
  have w10 := quietStep (i := ⟨10,by decide⟩) ha p10.frame p10.pc rfl rfl
    (show eval a.preset e.prog 10 s10 = s11 from regCopy _ _ 13 12) ⟨rfl,rfl⟩
  let s12 := (put s11 13 (get s11 13 - get s11 10)).advancePC
  have p12 : At e s12 12 := (p11.write (d := 13) (by decide) _).next
  have w11 := quietStep (i := ⟨11,by decide⟩) ha p11.frame p11.pc rfl rfl
    (show eval a.preset e.prog 11 s11 = s12 from subRegStep ..) ⟨rfl,rfl⟩
  let s13 := (put s12 15 (0)).advancePC
  have p13 : At e s13 13 := (p12.write (d := 15) (by decide) _).next
  have w12 := quietStep (i := ⟨12,by decide⟩) ha p12.frame p12.pc rfl rfl
    (show eval a.preset e.prog 12 s12 = s13 from movZStep _ _ 15 0) ⟨rfl,rfl⟩
  let s14 := (put s13 15 (get s13 15 - 1)).advancePC
  have p14 : At e s14 14 := (p13.write (d := 15) (by decide) _).next
  have w13 := quietStep (i := ⟨13,by decide⟩) ha p13.frame p13.pc rfl rfl
    (show eval a.preset e.prog 13 s13 = s14 from decrease _ _ 15) ⟨rfl,rfl⟩
  let s15 := (put s14 15 (get s14 15 - get s14 12)).advancePC
  have p15 : At e s15 15 := (p14.write (d := 15) (by decide) _).next
  have w14 := quietStep (i := ⟨14,by decide⟩) ha p14.frame p14.pc rfl rfl
    (show eval a.preset e.prog 14 s14 = s15 from subRegStep ..) ⟨rfl,rfl⟩
  let s16 := (put s15 12 (get s15 10)).advancePC
  have p16 : At e s16 16 := (p15.write (d := 12) (by decide) _).next
  have w15 := quietStep (i := ⟨15,by decide⟩) ha p15.frame p15.pc rfl rfl
    (show eval a.preset e.prog 15 s15 = s16 from regCopy _ _ 12 10) ⟨rfl,rfl⟩
  let s17 := (put s16 12 (get s16 12 ||| get s16 15)).advancePC
  have p17 : At e s17 17 := (p16.write (d := 12) (by decide) _).next
  have w16 := quietStep (i := ⟨16,by decide⟩) ha p16.frame p16.pc rfl rfl
    (show eval a.preset e.prog 16 s16 = s17 from regOr _ _ 12 15) ⟨rfl,rfl⟩
  let s18 := (put s17 12 (get s17 12 &&& get s17 13)).advancePC
  have p18 : At e s18 18 := (p17.write (d := 12) (by decide) _).next
  have w17 := quietStep (i := ⟨17,by decide⟩) ha p17.frame p17.pc rfl rfl
    (show eval a.preset e.prog 17 s17 = s18 from regAnd _ _ 12 13) ⟨rfl,rfl⟩
  let s19 := (put s18 15 (get s18 15 &&& get s18 10)).advancePC
  have p19 : At e s19 19 := (p18.write (d := 15) (by decide) _).next
  have w18 := quietStep (i := ⟨18,by decide⟩) ha p18.frame p18.pc rfl rfl
    (show eval a.preset e.prog 18 s18 = s19 from regAnd _ _ 15 10) ⟨rfl,rfl⟩
  let s20 := (put s19 12 (get s19 12 ||| get s19 15)).advancePC
  have p20 : At e s20 20 := (p19.write (d := 12) (by decide) _).next
  have w19 := quietStep (i := ⟨19,by decide⟩) ha p19.frame p19.pc rfl rfl
    (show eval a.preset e.prog 19 s19 = s20 from regOr _ _ 12 15) ⟨rfl,rfl⟩
  let s21 := (put s20 12 (get s20 12 >>> 63)).advancePC
  have p21 : At e s21 21 := (p20.write (d := 12) (by decide) _).next
  have w20 := quietStep (i := ⟨20,by decide⟩) ha p20.frame p20.pc rfl rfl
    (show eval a.preset e.prog 20 s20 = s21 from rfl) ⟨rfl,rfl⟩
  let s22 := (put s21 12 (get s21 12 - 1)).advancePC
  have p22 : At e s22 22 := (p21.write (d := 12) (by decide) _).next
  have w21 := quietStep (i := ⟨21,by decide⟩) ha p21.frame p21.pc rfl rfl
    (show eval a.preset e.prog 21 s21 = s22 from decrease _ _ 12) ⟨rfl,rfl⟩
  let s23 := (put s22 13 (get s22 13 &&& get s22 12)).advancePC
  have p23 : At e s23 23 := (p22.write (d := 13) (by decide) _).next
  have w22 := quietStep (i := ⟨22,by decide⟩) ha p22.frame p22.pc rfl rfl
    (show eval a.preset e.prog 22 s22 = s23 from regAnd _ _ 13 12) ⟨rfl,rfl⟩
  let s24 := (put s23 10 (get s23 10 + get s23 13)).advancePC
  have p24 : At e s24 24 := (p23.write (d := 10) (by decide) _).next
  have w23 := quietStep (i := ⟨23,by decide⟩) ha p23.frame p23.pc rfl rfl
    (show eval a.preset e.prog 23 s23 = s24 from addRegStep ..) ⟨rfl,rfl⟩
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w10 w11) w12) w13) w14) w15) w16) w17) w18) w19) w20) w21) w22) w23)
  refine ⟨s24,p24,?_,all⟩
  · skip
    simp (config := {decide := true}) only [getPutSame,getPutOther,getNext,s11,s12,s13,s14,s15,s16,s17,s18,s19,s20,s21,s22,s23,s24,hi,hb,test1,choose,field,SeenSize.ethRead_eq] <;> rfl

end Lantern.Proofs.ARM64.lantern_block_scratch
