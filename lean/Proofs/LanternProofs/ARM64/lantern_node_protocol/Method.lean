import LanternProofs.ARM64.lantern_node_protocol.Early

namespace Lantern.Proofs.ARM64.lantern_node_protocol

open Arm64 Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.NodeProtocol Lantern.Models
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision (Word)

set_option maxRecDepth 4096
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

open Lantern.Proofs.NodeProtocol

def methodTrace (e : Env) :=
  [quietEvent e 22,
   quietEvent e 23,
   quietEvent e 24,
   quietEvent e 25,
   quietEvent e 26,
   quietEvent e 27,
   quietEvent e 28,
   quietEvent e 29,
   quietEvent e 30,
   quietEvent e 31,
   quietEvent e 32]

theorem doMethod {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {s22 : State}
    (p22 : At e s22 22)
    (hi : get s22 10 = selected (addr (key m a)))
    (hw : get s22 15 = validMask (addr (key m a)))
    (hb : get s22 12 = early (selected (addr (key m a)))) :
    ∃ t, At e t 33 ∧
      get t 15 = validMask (addr (key m a)) ∧
      get t 13 = selected (addr (key m a)) <<< 1 ∧
      get t 12 = methodWord (addr (key m a)) ∧
      Fragment e s22 t (methodTrace e) := by
  let s23 := (put s22 13 (8)).advancePC
  have p23 : At e s23 23 := (p22.write (d := 13) (by decide) _).next
  have w22 := quietStep (i := ⟨22,by decide⟩) ha p22.frame p22.pc rfl rfl
    (show eval a.preset e.prog 22 s22 = s23 from movZStep _ _ 13 8) ⟨rfl,rfl⟩
  let s24 := (put s23 13 (get s23 13 - get s23 10)).advancePC
  have p24 : At e s24 24 := (p23.write (d := 13) (by decide) _).next
  have w23 := quietStep (i := ⟨23,by decide⟩) ha p23.frame p23.pc rfl rfl
    (show eval a.preset e.prog 23 s23 = s24 from subRegStep ..) ⟨rfl,rfl⟩
  let s25 := (put s24 13 (get s24 13 >>> 63)).advancePC
  have p25 : At e s25 25 := (p24.write (d := 13) (by decide) _).next
  have w24 := quietStep (i := ⟨24,by decide⟩) ha p24.frame p24.pc rfl rfl
    (show eval a.preset e.prog 24 s24 = s25 from rfl) ⟨rfl,rfl⟩
  let s26 := (put s25 12 (get s25 12 - get s25 13)).advancePC
  have p26 : At e s26 26 := (p25.write (d := 12) (by decide) _).next
  have w25 := quietStep (i := ⟨25,by decide⟩) ha p25.frame p25.pc rfl rfl
    (show eval a.preset e.prog 25 s25 = s26 from subRegStep ..) ⟨rfl,rfl⟩
  let s27 := (put s26 13 (9)).advancePC
  have p27 : At e s27 27 := (p26.write (d := 13) (by decide) _).next
  have w26 := quietStep (i := ⟨26,by decide⟩) ha p26.frame p26.pc rfl rfl
    (show eval a.preset e.prog 26 s26 = s27 from movZStep _ _ 13 9) ⟨rfl,rfl⟩
  let s28 := (put s27 13 (get s27 13 - get s27 10)).advancePC
  have p28 : At e s28 28 := (p27.write (d := 13) (by decide) _).next
  have w27 := quietStep (i := ⟨27,by decide⟩) ha p27.frame p27.pc rfl rfl
    (show eval a.preset e.prog 27 s27 = s28 from subRegStep ..) ⟨rfl,rfl⟩
  let s29 := (put s28 13 (get s28 13 >>> 63)).advancePC
  have p29 : At e s29 29 := (p28.write (d := 13) (by decide) _).next
  have w28 := quietStep (i := ⟨28,by decide⟩) ha p28.frame p28.pc rfl rfl
    (show eval a.preset e.prog 28 s28 = s29 from rfl) ⟨rfl,rfl⟩
  let s30 := (put s29 12 (get s29 12 - get s29 13)).advancePC
  have p30 : At e s30 30 := (p29.write (d := 12) (by decide) _).next
  have w29 := quietStep (i := ⟨29,by decide⟩) ha p29.frame p29.pc rfl rfl
    (show eval a.preset e.prog 29 s29 = s30 from subRegStep ..) ⟨rfl,rfl⟩
  let s31 := (put s30 12 (get s30 12 &&& get s30 15)).advancePC
  have p31 : At e s31 31 := (p30.write (d := 12) (by decide) _).next
  have w30 := quietStep (i := ⟨30,by decide⟩) ha p30.frame p30.pc rfl rfl
    (show eval a.preset e.prog 30 s30 = s31 from regAnd _ _ 12 15) ⟨rfl,rfl⟩
  let s32 := (put s31 13 (get s31 10)).advancePC
  have p32 : At e s32 32 := (p31.write (d := 13) (by decide) _).next
  have w31 := quietStep (i := ⟨31,by decide⟩) ha p31.frame p31.pc rfl rfl
    (show eval a.preset e.prog 31 s31 = s32 from regCopy _ _ 13 10) ⟨rfl,rfl⟩
  let s33 := (put s32 13 (get s32 13 <<< 1)).advancePC
  have p33 : At e s33 33 := (p32.write (d := 13) (by decide) _).next
  have w32 := quietStep (i := ⟨32,by decide⟩) ha p32.frame p32.pc rfl rfl
    (show eval a.preset e.prog 32 s32 = s33 from rfl) ⟨rfl,rfl⟩
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w22 w23) w24) w25) w26) w27) w28) w29) w30) w31) w32)
  refine ⟨s33,p33,?_,?_,?_,all⟩
  · skip
    simp (config := {decide := true}) only [getPutSame,getPutOther,getNext,s23,s24,s25,s26,s27,s28,s29,s30,s31,s32,s33,hi,hw,hb] <;> rfl
  · skip
    simp (config := {decide := true}) only [getPutSame,getPutOther,getNext,s23,s24,s25,s26,s27,s28,s29,s30,s31,s32,s33,hi,hw,hb] <;> rfl
  · skip
    simp (config := {decide := true}) only [getPutSame,getPutOther,getNext,s23,s24,s25,s26,s27,s28,s29,s30,s31,s32,s33,hi,hw,hb] <;> rfl

end Lantern.Proofs.ARM64.lantern_node_protocol
