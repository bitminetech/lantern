import LanternProofs.ARM64.lantern_ptc_at.Slice

namespace Lantern.Proofs.ARM64.lantern_ptc_at

open Arm64 Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.PtcAt Lantern.Models
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision (Word)

set_option maxRecDepth 4096
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

open Lantern.Proofs.PtcAt

def tagTrace (e : Env) :=
  [quietEvent e 8,
   quietEvent e 9,
   quietEvent e 10,
   quietEvent e 11,
   quietEvent e 12,
   quietEvent e 13]

theorem doTag {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {s8 : State}
    (p8 : At e s8 8)
    (hv : get s8 14 = ((addr (currentSlot m a)) >>> amount (addr (Lantern.Reference.PtcAt.shift m a))) <<< amount (addr (Lantern.Reference.PtcAt.shift m a)))
    (hw : get s8 15 = (addr (currentSlot m a)) >>> amount (addr (Lantern.Reference.PtcAt.shift m a)))
    (hi : get s8 10 = addr (forkEpoch m a))
    (hb : get s8 12 = addr (requested m a))
    (ht : get s8 11 = addr (requested m a))
    (hu : get s8 13 = addr (Lantern.Reference.PtcAt.shift m a)) :
    ∃ t, At e t 14 ∧
      get t 12 = raw (addr (currentSlot m a)) (addr (requested m a)) (addr (Lantern.Reference.PtcAt.shift m a)) ∧
      get t 10 = addr (forkEpoch m a) ∧
      get t 15 = (addr (currentSlot m a)) >>> amount (addr (Lantern.Reference.PtcAt.shift m a)) ∧
      get t 14 = (addr (requested m a)) >>> amount (addr (Lantern.Reference.PtcAt.shift m a)) ∧
      Fragment e s8 t (tagTrace e) := by
  let s9 := (put s8 12 (get s8 12 - get s8 14)).advancePC
  have p9 : At e s9 9 := (p8.write (d := 12) (by decide) _).next
  have w8 := quietStep (i := ⟨8,by decide⟩) ha p8.frame p8.pc rfl rfl
    (show eval a.preset e.prog 8 s8 = s9 from subRegStep ..) ⟨rfl,rfl⟩
  let s10 := (put s9 14 (1)).advancePC
  have p10 : At e s10 10 := (p9.write (d := 14) (by decide) _).next
  have w9 := quietStep (i := ⟨9,by decide⟩) ha p9.frame p9.pc rfl rfl
    (show eval a.preset e.prog 9 s9 = s10 from movZStep _ _ 14 1) ⟨rfl,rfl⟩
  let s11 := (put s10 14 (get s10 14 <<< ((get s10 13).toNat % 64))).advancePC
  have p11 : At e s11 11 := (p10.write (d := 14) (by decide) _).next
  have w10 := quietStep (i := ⟨10,by decide⟩) ha p10.frame p10.pc rfl rfl
    (show eval a.preset e.prog 10 s10 = s11 from rfl) ⟨rfl,rfl⟩
  let s12 := (put s11 12 (get s11 12 + get s11 14)).advancePC
  have p12 : At e s12 12 := (p11.write (d := 12) (by decide) _).next
  have w11 := quietStep (i := ⟨11,by decide⟩) ha p11.frame p11.pc rfl rfl
    (show eval a.preset e.prog 11 s11 = s12 from addRegStep ..) ⟨rfl,rfl⟩
  let s13 := (put s12 14 (get s12 11)).advancePC
  have p13 : At e s13 13 := (p12.write (d := 14) (by decide) _).next
  have w12 := quietStep (i := ⟨12,by decide⟩) ha p12.frame p12.pc rfl rfl
    (show eval a.preset e.prog 12 s12 = s13 from regCopy _ _ 14 11) ⟨rfl,rfl⟩
  let s14 := (put s13 14 (get s13 14 >>> ((get s13 13).toNat % 64))).advancePC
  have p14 : At e s14 14 := (p13.write (d := 14) (by decide) _).next
  have w13 := quietStep (i := ⟨13,by decide⟩) ha p13.frame p13.pc rfl rfl
    (show eval a.preset e.prog 13 s13 = s14 from rfl) ⟨rfl,rfl⟩
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w8 w9) w10) w11) w12) w13)
  refine ⟨s14,p14,?_,?_,?_,?_,all⟩
  · skip
    simp (config := {decide := true}) only [getPutSame,getPutOther,getNext,s9,s10,s11,s12,s13,s14,hv,hw,hi,hb,ht,hu] <;> rfl
  · skip
    simp (config := {decide := true}) only [getPutSame,getPutOther,getNext,s9,s10,s11,s12,s13,s14,hv,hw,hi,hb,ht,hu] <;> rfl
  · skip
    simp (config := {decide := true}) only [getPutSame,getPutOther,getNext,s9,s10,s11,s12,s13,s14,hv,hw,hi,hb,ht,hu] <;> rfl
  · skip
    simp (config := {decide := true}) only [getPutSame,getPutOther,getNext,s9,s10,s11,s12,s13,s14,hv,hw,hi,hb,ht,hu] <;> rfl

end Lantern.Proofs.ARM64.lantern_ptc_at
