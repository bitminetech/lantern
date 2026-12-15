import LanternProofs.ARM64.lantern_ptc_at.Header

namespace Lantern.Proofs.ARM64.lantern_ptc_at

open Arm64 Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.PtcAt Lantern.Models
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision (Word)

set_option maxRecDepth 4096
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

open Lantern.Proofs.PtcAt

def encodeTrace (e : Env) :=
  [quietEvent e 24,
   quietEvent e 25,
   quietEvent e 26,
   quietEvent e 27,
   quietEvent e 28,
   quietEvent e 29,
   quietEvent e 30,
   quietEvent e 31]

theorem doEncode {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) {s24 : State}
    (p24 : At e s24 24)
    (hb : get s24 12 = raw (addr (currentSlot m a)) (addr (requested m a)) (addr (Lantern.Reference.PtcAt.shift m a)))
    (ht : get s24 11 = invalid (addr (currentSlot m a)) (addr (requested m a)) (addr (forkEpoch m a)) (addr (Lantern.Reference.PtcAt.shift m a))) :
    ∃ t, At e t 32 ∧
      get t 12 = addr (resultWord m a) ∧
      get t 11 = addr (resultSize m a) ∧
      Fragment e s24 t (encodeTrace e) := by
  let s25 := (put s24 10 (0)).advancePC
  have p25 : At e s25 25 := (p24.write (d := 10) (by decide) _).next
  have w24 := quietStep (i := ⟨24,by decide⟩) ha p24.frame p24.pc rfl rfl
    (show eval a.preset e.prog 24 s24 = s25 from movZStep _ _ 10 0) ⟨rfl,rfl⟩
  let s26 := (put s25 10 (get s25 10 - get s25 11)).advancePC
  have p26 : At e s26 26 := (p25.write (d := 10) (by decide) _).next
  have w25 := quietStep (i := ⟨25,by decide⟩) ha p25.frame p25.pc rfl rfl
    (show eval a.preset e.prog 25 s25 = s26 from subRegStep ..) ⟨rfl,rfl⟩
  let s27 := (put s26 15 (1)).advancePC
  have p27 : At e s27 27 := (p26.write (d := 15) (by decide) _).next
  have w26 := quietStep (i := ⟨26,by decide⟩) ha p26.frame p26.pc rfl rfl
    (show eval a.preset e.prog 26 s26 = s27 from movZStep _ _ 15 1) ⟨rfl,rfl⟩
  let s28 := (put s27 11 (get s27 11 - get s27 15)).advancePC
  have p28 : At e s28 28 := (p27.write (d := 11) (by decide) _).next
  have w27 := quietStep (i := ⟨27,by decide⟩) ha p27.frame p27.pc rfl rfl
    (show eval a.preset e.prog 27 s27 = s28 from subRegStep ..) ⟨rfl,rfl⟩
  let s29 := (put s28 12 (get s28 12 &&& get s28 11)).advancePC
  have p29 : At e s29 29 := (p28.write (d := 12) (by decide) _).next
  have w28 := quietStep (i := ⟨28,by decide⟩) ha p28.frame p28.pc rfl rfl
    (show eval a.preset e.prog 28 s28 = s29 from regAnd _ _ 12 11) ⟨rfl,rfl⟩
  let s30 := (put s29 13 (71)).advancePC
  have p30 : At e s30 30 := (p29.write (d := 13) (by decide) _).next
  have w29 := quietStep (i := ⟨29,by decide⟩) ha p29.frame p29.pc rfl rfl
    (show eval a.preset e.prog 29 s29 = s30 from movZStep _ _ 13 71) ⟨rfl,rfl⟩
  let s31 := (put s30 10 (get s30 10 &&& get s30 13)).advancePC
  have p31 : At e s31 31 := (p30.write (d := 10) (by decide) _).next
  have w30 := quietStep (i := ⟨30,by decide⟩) ha p30.frame p30.pc rfl rfl
    (show eval a.preset e.prog 30 s30 = s31 from regAnd _ _ 10 13) ⟨rfl,rfl⟩
  let s32 := (put s31 11 (get s31 10)).advancePC
  have p32 : At e s32 32 := (p31.write (d := 11) (by decide) _).next
  have w31 := quietStep (i := ⟨31,by decide⟩) ha p31.frame p31.pc rfl rfl
    (show eval a.preset e.prog 31 s31 = s32 from regCopy _ _ 11 10) ⟨rfl,rfl⟩
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w24 w25) w26) w27) w28) w29) w30) w31)
  refine ⟨s32,p32,?_,?_,all⟩
  · rw [← (computed he).1]
    simp (config := {decide := true}) only [getPutSame,getPutOther,getNext,s25,s26,s27,s28,s29,s30,s31,s32,hb,ht] <;> rfl
  · rw [← (computed he).2.1]
    simp (config := {decide := true}) only [getPutSame,getPutOther,getNext,s25,s26,s27,s28,s29,s30,s31,s32,hb,ht] <;> rfl

end Lantern.Proofs.ARM64.lantern_ptc_at
