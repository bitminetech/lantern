import LanternProofs.ARM64.lantern_node_protocol.Select

namespace Lantern.Proofs.ARM64.lantern_node_protocol

open Arm64 Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.NodeProtocol Lantern.Models
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision (Word)

set_option maxRecDepth 4096
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

open Lantern.Proofs.NodeProtocol

def earlyTrace (e : Env) :=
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
   quietEvent e 21]

theorem doEarly {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {s10 : State}
    (p10 : At e s10 10)
    (hi : get s10 10 = selected (addr (key m a)))
    (hw : get s10 15 = validMask (addr (key m a)))
    (hb : get s10 12 = selected (addr (key m a)) + 1) :
    ∃ t, At e t 22 ∧
      get t 10 = selected (addr (key m a)) ∧
      get t 15 = validMask (addr (key m a)) ∧
      get t 12 = early (selected (addr (key m a))) ∧
      Fragment e s10 t (earlyTrace e) := by
  let s11 := (put s10 13 (0)).advancePC
  have p11 : At e s11 11 := (p10.write (d := 13) (by decide) _).next
  have w10 := quietStep (i := ⟨10,by decide⟩) ha p10.frame p10.pc rfl rfl
    (show eval a.preset e.prog 10 s10 = s11 from movZStep _ _ 13 0) ⟨rfl,rfl⟩
  let s12 := (put s11 13 (get s11 13 - get s11 10)).advancePC
  have p12 : At e s12 12 := (p11.write (d := 13) (by decide) _).next
  have w11 := quietStep (i := ⟨11,by decide⟩) ha p11.frame p11.pc rfl rfl
    (show eval a.preset e.prog 11 s11 = s12 from subRegStep ..) ⟨rfl,rfl⟩
  let s13 := (put s12 13 (get s12 13 >>> 63)).advancePC
  have p13 : At e s13 13 := (p12.write (d := 13) (by decide) _).next
  have w12 := quietStep (i := ⟨12,by decide⟩) ha p12.frame p12.pc rfl rfl
    (show eval a.preset e.prog 12 s12 = s13 from rfl) ⟨rfl,rfl⟩
  let s14 := (put s13 12 (get s13 12 - get s13 13)).advancePC
  have p14 : At e s14 14 := (p13.write (d := 12) (by decide) _).next
  have w13 := quietStep (i := ⟨13,by decide⟩) ha p13.frame p13.pc rfl rfl
    (show eval a.preset e.prog 13 s13 = s14 from subRegStep ..) ⟨rfl,rfl⟩
  let s15 := (put s14 13 (3)).advancePC
  have p15 : At e s15 15 := (p14.write (d := 13) (by decide) _).next
  have w14 := quietStep (i := ⟨14,by decide⟩) ha p14.frame p14.pc rfl rfl
    (show eval a.preset e.prog 14 s14 = s15 from movZStep _ _ 13 3) ⟨rfl,rfl⟩
  let s16 := (put s15 13 (get s15 13 - get s15 10)).advancePC
  have p16 : At e s16 16 := (p15.write (d := 13) (by decide) _).next
  have w15 := quietStep (i := ⟨15,by decide⟩) ha p15.frame p15.pc rfl rfl
    (show eval a.preset e.prog 15 s15 = s16 from subRegStep ..) ⟨rfl,rfl⟩
  let s17 := (put s16 13 (get s16 13 >>> 63)).advancePC
  have p17 : At e s17 17 := (p16.write (d := 13) (by decide) _).next
  have w16 := quietStep (i := ⟨16,by decide⟩) ha p16.frame p16.pc rfl rfl
    (show eval a.preset e.prog 16 s16 = s17 from rfl) ⟨rfl,rfl⟩
  let s18 := (put s17 12 (get s17 12 - get s17 13)).advancePC
  have p18 : At e s18 18 := (p17.write (d := 12) (by decide) _).next
  have w17 := quietStep (i := ⟨17,by decide⟩) ha p17.frame p17.pc rfl rfl
    (show eval a.preset e.prog 17 s17 = s18 from subRegStep ..) ⟨rfl,rfl⟩
  let s19 := (put s18 13 (5)).advancePC
  have p19 : At e s19 19 := (p18.write (d := 13) (by decide) _).next
  have w18 := quietStep (i := ⟨18,by decide⟩) ha p18.frame p18.pc rfl rfl
    (show eval a.preset e.prog 18 s18 = s19 from movZStep _ _ 13 5) ⟨rfl,rfl⟩
  let s20 := (put s19 13 (get s19 13 - get s19 10)).advancePC
  have p20 : At e s20 20 := (p19.write (d := 13) (by decide) _).next
  have w19 := quietStep (i := ⟨19,by decide⟩) ha p19.frame p19.pc rfl rfl
    (show eval a.preset e.prog 19 s19 = s20 from subRegStep ..) ⟨rfl,rfl⟩
  let s21 := (put s20 13 (get s20 13 >>> 63)).advancePC
  have p21 : At e s21 21 := (p20.write (d := 13) (by decide) _).next
  have w20 := quietStep (i := ⟨20,by decide⟩) ha p20.frame p20.pc rfl rfl
    (show eval a.preset e.prog 20 s20 = s21 from rfl) ⟨rfl,rfl⟩
  let s22 := (put s21 12 (get s21 12 - get s21 13)).advancePC
  have p22 : At e s22 22 := (p21.write (d := 12) (by decide) _).next
  have w21 := quietStep (i := ⟨21,by decide⟩) ha p21.frame p21.pc rfl rfl
    (show eval a.preset e.prog 21 s21 = s22 from subRegStep ..) ⟨rfl,rfl⟩
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w10 w11) w12) w13) w14) w15) w16) w17) w18) w19) w20) w21)
  refine ⟨s22,p22,?_,?_,?_,all⟩
  · skip
    simp (config := {decide := true}) only [getPutSame,getPutOther,getNext,s11,s12,s13,s14,s15,s16,s17,s18,s19,s20,s21,s22,hi,hw,hb] <;> rfl
  · skip
    simp (config := {decide := true}) only [getPutSame,getPutOther,getNext,s11,s12,s13,s14,s15,s16,s17,s18,s19,s20,s21,s22,hi,hw,hb] <;> rfl
  · skip
    simp (config := {decide := true}) only [getPutSame,getPutOther,getNext,s11,s12,s13,s14,s15,s16,s17,s18,s19,s20,s21,s22,hi,hw,hb] <;> rfl

end Lantern.Proofs.ARM64.lantern_node_protocol
