import LanternProofs.ARM64.lantern_ptc_at.Tag

namespace Lantern.Proofs.ARM64.lantern_ptc_at

open Arm64 Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.PtcAt Lantern.Models
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision (Word)

set_option maxRecDepth 4096
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

open Lantern.Proofs.PtcAt

def headerTrace (e : Env) :=
  [quietEvent e 14,
   quietEvent e 15,
   quietEvent e 16,
   quietEvent e 17,
   quietEvent e 18,
   quietEvent e 19,
   quietEvent e 20,
   quietEvent e 21,
   quietEvent e 22,
   quietEvent e 23]

theorem doHeader {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {s14 : State}
    (p14 : At e s14 14)
    (hb : get s14 12 = raw (addr (currentSlot m a)) (addr (requested m a)) (addr (Lantern.Reference.PtcAt.shift m a)))
    (hi : get s14 10 = addr (forkEpoch m a))
    (hw : get s14 15 = (addr (currentSlot m a)) >>> amount (addr (Lantern.Reference.PtcAt.shift m a)))
    (hv : get s14 14 = (addr (requested m a)) >>> amount (addr (Lantern.Reference.PtcAt.shift m a))) :
    ∃ t, At e t 24 ∧
      get t 12 = raw (addr (currentSlot m a)) (addr (requested m a)) (addr (Lantern.Reference.PtcAt.shift m a)) ∧
      get t 11 = invalid (addr (currentSlot m a)) (addr (requested m a)) (addr (forkEpoch m a)) (addr (Lantern.Reference.PtcAt.shift m a)) ∧
      Fragment e s14 t (headerTrace e) := by
  let s15 := (put s14 11 (get s14 14)).advancePC
  have p15 : At e s15 15 := (p14.write (d := 11) (by decide) _).next
  have w14 := quietStep (i := ⟨14,by decide⟩) ha p14.frame p14.pc rfl rfl
    (show eval a.preset e.prog 14 s14 = s15 from regCopy _ _ 11 14) ⟨rfl,rfl⟩
  let s16 := (put s15 11 (get s15 11 - get s15 10)).advancePC
  have p16 : At e s16 16 := (p15.write (d := 11) (by decide) _).next
  have w15 := quietStep (i := ⟨15,by decide⟩) ha p15.frame p15.pc rfl rfl
    (show eval a.preset e.prog 15 s15 = s16 from subRegStep ..) ⟨rfl,rfl⟩
  let s17 := (put s16 11 (get s16 11 ||| get s16 10)).advancePC
  have p17 : At e s17 17 := (p16.write (d := 11) (by decide) _).next
  have w16 := quietStep (i := ⟨16,by decide⟩) ha p16.frame p16.pc rfl rfl
    (show eval a.preset e.prog 16 s16 = s17 from regOr _ _ 11 10) ⟨rfl,rfl⟩
  let s18 := (put s17 14 (get s17 14 + 1)).advancePC
  have p18 : At e s18 18 := (p17.write (d := 14) (by decide) _).next
  have w17 := quietStep (i := ⟨17,by decide⟩) ha p17.frame p17.pc rfl rfl
    (show eval a.preset e.prog 17 s17 = s18 from increase _ _ 14 1) ⟨rfl,rfl⟩
  let s19 := (put s18 14 (get s18 14 - get s18 15)).advancePC
  have p19 : At e s19 19 := (p18.write (d := 14) (by decide) _).next
  have w18 := quietStep (i := ⟨18,by decide⟩) ha p18.frame p18.pc rfl rfl
    (show eval a.preset e.prog 18 s18 = s19 from subRegStep ..) ⟨rfl,rfl⟩
  let s20 := (put s19 11 (get s19 11 ||| get s19 14)).advancePC
  have p20 : At e s20 20 := (p19.write (d := 11) (by decide) _).next
  have w19 := quietStep (i := ⟨19,by decide⟩) ha p19.frame p19.pc rfl rfl
    (show eval a.preset e.prog 19 s19 = s20 from regOr _ _ 11 14) ⟨rfl,rfl⟩
  let s21 := (put s20 15 (2)).advancePC
  have p21 : At e s21 21 := (p20.write (d := 15) (by decide) _).next
  have w20 := quietStep (i := ⟨20,by decide⟩) ha p20.frame p20.pc rfl rfl
    (show eval a.preset e.prog 20 s20 = s21 from movZStep _ _ 15 2) ⟨rfl,rfl⟩
  let s22 := (put s21 15 (get s21 15 - get s21 14)).advancePC
  have p22 : At e s22 22 := (p21.write (d := 15) (by decide) _).next
  have w21 := quietStep (i := ⟨21,by decide⟩) ha p21.frame p21.pc rfl rfl
    (show eval a.preset e.prog 21 s21 = s22 from subRegStep ..) ⟨rfl,rfl⟩
  let s23 := (put s22 11 (get s22 11 ||| get s22 15)).advancePC
  have p23 : At e s23 23 := (p22.write (d := 11) (by decide) _).next
  have w22 := quietStep (i := ⟨22,by decide⟩) ha p22.frame p22.pc rfl rfl
    (show eval a.preset e.prog 22 s22 = s23 from regOr _ _ 11 15) ⟨rfl,rfl⟩
  let s24 := (put s23 11 (get s23 11 >>> 63)).advancePC
  have p24 : At e s24 24 := (p23.write (d := 11) (by decide) _).next
  have w23 := quietStep (i := ⟨23,by decide⟩) ha p23.frame p23.pc rfl rfl
    (show eval a.preset e.prog 23 s23 = s24 from rfl) ⟨rfl,rfl⟩
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w14 w15) w16) w17) w18) w19) w20) w21) w22) w23)
  refine ⟨s24,p24,?_,?_,all⟩
  · skip
    simp (config := {decide := true}) only [getPutSame,getPutOther,getNext,s15,s16,s17,s18,s19,s20,s21,s22,s23,s24,hb,hi,hw,hv] <;> rfl
  · skip
    simp (config := {decide := true}) only [getPutSame,getPutOther,getNext,s15,s16,s17,s18,s19,s20,s21,s22,s23,s24,hb,hi,hw,hv] <;> rfl

end Lantern.Proofs.ARM64.lantern_ptc_at
