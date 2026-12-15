import LanternProofs.ARM64.lantern_payload_vote.Group0

namespace Lantern.Proofs.ARM64.lantern_payload_vote

open Arm64 Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.PayloadVote Lantern.Models
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision (Word)

set_option maxRecDepth 4096
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

open Lantern.Proofs.PayloadVote

set_option maxHeartbeats 5000000

def count0Trace (e : Env) (a : Args) :=
  [quietEvent e 17,
   quietEvent e 18,
   readEvent e 19 (a.view+16),
   quietEvent e 20,
   quietEvent e 21,
   quietEvent e 22,
   quietEvent e 23,
   quietEvent e 24,
   readEvent e 25 (a.view+24),
   quietEvent e 26,
   quietEvent e 27,
   quietEvent e 28,
   quietEvent e 29]

theorem doCount0 {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) {s17 : State}
    (p17 : At e s17 17)
    (hb : get s17 12 = nibbles (matching m a 0)) :
    ∃ t, At e t 30 ∧
      get t 10 = accumulate m a 1 ∧
      Fragment e s17 t (count0Trace e a) := by
  let s18 := (put s17 13 (get s17 12)).advancePC
  have p18 : At e s18 18 := (p17.write (d := 13) (by decide) _).next
  have w17 := quietStep (i := ⟨17,by decide⟩) ha p17.frame p17.pc rfl rfl
    (show eval a.preset e.prog 17 s17 = s18 from regCopy _ _ 13 12) ⟨rfl,rfl⟩
  let s19 := (put s18 13 (get s18 13 >>> 4)).advancePC
  have p19 : At e s19 19 := (p18.write (d := 13) (by decide) _).next
  have w18 := quietStep (i := ⟨18,by decide⟩) ha p18.frame p18.pc rfl rfl
    (show eval a.preset e.prog 18 s18 = s19 from rfl) ⟨rfl,rfl⟩
  let s20 := (put s19 15 (addr (u64At m (a.view+16)))).advancePC
  have p20 : At e s20 20 := (p19.write (d := 15) (by decide) _).next
  have w19 := readWordStep (i := ⟨19,by decide⟩) ha p19 (reg := 15) (off := 16) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s21 := (put s20 13 (get s20 13 &&& get s20 15)).advancePC
  have p21 : At e s21 21 := (p20.write (d := 13) (by decide) _).next
  have w20 := quietStep (i := ⟨20,by decide⟩) ha p20.frame p20.pc rfl rfl
    (show eval a.preset e.prog 20 s20 = s21 from regAnd _ _ 13 15) ⟨rfl,rfl⟩
  let s22 := (put s21 12 (get s21 12 &&& get s21 15)).advancePC
  have p22 : At e s22 22 := (p21.write (d := 12) (by decide) _).next
  have w21 := quietStep (i := ⟨21,by decide⟩) ha p21.frame p21.pc rfl rfl
    (show eval a.preset e.prog 21 s21 = s22 from regAnd _ _ 12 15) ⟨rfl,rfl⟩
  let s23 := (put s22 12 (get s22 12 + get s22 13)).advancePC
  have p23 : At e s23 23 := (p22.write (d := 12) (by decide) _).next
  have w22 := quietStep (i := ⟨22,by decide⟩) ha p22.frame p22.pc rfl rfl
    (show eval a.preset e.prog 22 s22 = s23 from addRegStep ..) ⟨rfl,rfl⟩
  let s24 := (put s23 13 (get s23 12)).advancePC
  have p24 : At e s24 24 := (p23.write (d := 13) (by decide) _).next
  have w23 := quietStep (i := ⟨23,by decide⟩) ha p23.frame p23.pc rfl rfl
    (show eval a.preset e.prog 23 s23 = s24 from regCopy _ _ 13 12) ⟨rfl,rfl⟩
  let s25 := (put s24 13 (get s24 13 >>> 8)).advancePC
  have p25 : At e s25 25 := (p24.write (d := 13) (by decide) _).next
  have w24 := quietStep (i := ⟨24,by decide⟩) ha p24.frame p24.pc rfl rfl
    (show eval a.preset e.prog 24 s24 = s25 from rfl) ⟨rfl,rfl⟩
  let s26 := (put s25 15 (addr (u64At m (a.view+24)))).advancePC
  have p26 : At e s26 26 := (p25.write (d := 15) (by decide) _).next
  have w25 := readWordStep (i := ⟨25,by decide⟩) ha p25 (reg := 15) (off := 24) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s27 := (put s26 13 (get s26 13 &&& get s26 15)).advancePC
  have p27 : At e s27 27 := (p26.write (d := 13) (by decide) _).next
  have w26 := quietStep (i := ⟨26,by decide⟩) ha p26.frame p26.pc rfl rfl
    (show eval a.preset e.prog 26 s26 = s27 from regAnd _ _ 13 15) ⟨rfl,rfl⟩
  let s28 := (put s27 12 (get s27 12 &&& get s27 15)).advancePC
  have p28 : At e s28 28 := (p27.write (d := 12) (by decide) _).next
  have w27 := quietStep (i := ⟨27,by decide⟩) ha p27.frame p27.pc rfl rfl
    (show eval a.preset e.prog 27 s27 = s28 from regAnd _ _ 12 15) ⟨rfl,rfl⟩
  let s29 := (put s28 12 (get s28 12 + get s28 13)).advancePC
  have p29 : At e s29 29 := (p28.write (d := 12) (by decide) _).next
  have w28 := quietStep (i := ⟨28,by decide⟩) ha p28.frame p28.pc rfl rfl
    (show eval a.preset e.prog 28 s28 = s29 from addRegStep ..) ⟨rfl,rfl⟩
  let s30 := (put s29 10 (get s29 12)).advancePC
  have p30 : At e s30 30 := (p29.write (d := 10) (by decide) _).next
  have w29 := quietStep (i := ⟨29,by decide⟩) ha p29.frame p29.pc rfl rfl
    (show eval a.preset e.prog 29 s29 = s30 from regCopy _ _ 10 12) ⟨rfl,rfl⟩
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w17 w18) w19) w20) w21) w22) w23) w24) w25) w26) w27) w28) w29)
  refine ⟨s30,p30,?_,all⟩
  · skip
    rw [accumulate,accumulate,show (0 : Lantern.Reference.Address) = 0#64 from rfl,BitVec.zero_add]
    have m4 := he.mask4
    rw [field,SeenSize.ethRead_eq] at m4
    have m8 := he.mask8
    rw [field,SeenSize.ethRead_eq] at m8
    simp (config := {decide := true}) only [getPutSame,getPutOther,getNext,s18,s19,s20,s21,s22,s23,s24,s25,s26,s27,s28,s29,s30,hb,Lantern.Reference.PayloadVote.word,field,SeenSize.ethRead_eq,u64At,packed,octets,merge,mask4,mask8,m4,m8] <;> rfl

end Lantern.Proofs.ARM64.lantern_payload_vote
