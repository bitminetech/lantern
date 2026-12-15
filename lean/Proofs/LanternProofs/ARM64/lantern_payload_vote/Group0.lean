import LanternProofs.ARM64.lantern_payload_vote.Read0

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

def group0Trace (e : Env) (a : Args) :=
  [quietEvent e 5,
   quietEvent e 6,
   readEvent e 7 (a.view+0),
   quietEvent e 8,
   quietEvent e 9,
   quietEvent e 10,
   quietEvent e 11,
   quietEvent e 12,
   readEvent e 13 (a.view+8),
   quietEvent e 14,
   quietEvent e 15,
   quietEvent e 16]

theorem doGroup0 {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) {s5 : State}
    (p5 : At e s5 5)
    (hb : get s5 12 = matching m a 0) :
    ∃ t, At e t 17 ∧
      get t 12 = nibbles (matching m a 0) ∧
      Fragment e s5 t (group0Trace e a) := by
  let s6 := (put s5 13 (get s5 12)).advancePC
  have p6 : At e s6 6 := (p5.write (d := 13) (by decide) _).next
  have w5 := quietStep (i := ⟨5,by decide⟩) ha p5.frame p5.pc rfl rfl
    (show eval a.preset e.prog 5 s5 = s6 from regCopy _ _ 13 12) ⟨rfl,rfl⟩
  let s7 := (put s6 13 (get s6 13 >>> 1)).advancePC
  have p7 : At e s7 7 := (p6.write (d := 13) (by decide) _).next
  have w6 := quietStep (i := ⟨6,by decide⟩) ha p6.frame p6.pc rfl rfl
    (show eval a.preset e.prog 6 s6 = s7 from rfl) ⟨rfl,rfl⟩
  let s8 := (put s7 15 (addr (u64At m (a.view+0)))).advancePC
  have p8 : At e s8 8 := (p7.write (d := 15) (by decide) _).next
  have w7 := readWordStep (i := ⟨7,by decide⟩) ha p7 (reg := 15) (off := 0) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s9 := (put s8 13 (get s8 13 &&& get s8 15)).advancePC
  have p9 : At e s9 9 := (p8.write (d := 13) (by decide) _).next
  have w8 := quietStep (i := ⟨8,by decide⟩) ha p8.frame p8.pc rfl rfl
    (show eval a.preset e.prog 8 s8 = s9 from regAnd _ _ 13 15) ⟨rfl,rfl⟩
  let s10 := (put s9 12 (get s9 12 &&& get s9 15)).advancePC
  have p10 : At e s10 10 := (p9.write (d := 12) (by decide) _).next
  have w9 := quietStep (i := ⟨9,by decide⟩) ha p9.frame p9.pc rfl rfl
    (show eval a.preset e.prog 9 s9 = s10 from regAnd _ _ 12 15) ⟨rfl,rfl⟩
  let s11 := (put s10 12 (get s10 12 + get s10 13)).advancePC
  have p11 : At e s11 11 := (p10.write (d := 12) (by decide) _).next
  have w10 := quietStep (i := ⟨10,by decide⟩) ha p10.frame p10.pc rfl rfl
    (show eval a.preset e.prog 10 s10 = s11 from addRegStep ..) ⟨rfl,rfl⟩
  let s12 := (put s11 13 (get s11 12)).advancePC
  have p12 : At e s12 12 := (p11.write (d := 13) (by decide) _).next
  have w11 := quietStep (i := ⟨11,by decide⟩) ha p11.frame p11.pc rfl rfl
    (show eval a.preset e.prog 11 s11 = s12 from regCopy _ _ 13 12) ⟨rfl,rfl⟩
  let s13 := (put s12 13 (get s12 13 >>> 2)).advancePC
  have p13 : At e s13 13 := (p12.write (d := 13) (by decide) _).next
  have w12 := quietStep (i := ⟨12,by decide⟩) ha p12.frame p12.pc rfl rfl
    (show eval a.preset e.prog 12 s12 = s13 from rfl) ⟨rfl,rfl⟩
  let s14 := (put s13 15 (addr (u64At m (a.view+8)))).advancePC
  have p14 : At e s14 14 := (p13.write (d := 15) (by decide) _).next
  have w13 := readWordStep (i := ⟨13,by decide⟩) ha p13 (reg := 15) (off := 8) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s15 := (put s14 13 (get s14 13 &&& get s14 15)).advancePC
  have p15 : At e s15 15 := (p14.write (d := 13) (by decide) _).next
  have w14 := quietStep (i := ⟨14,by decide⟩) ha p14.frame p14.pc rfl rfl
    (show eval a.preset e.prog 14 s14 = s15 from regAnd _ _ 13 15) ⟨rfl,rfl⟩
  let s16 := (put s15 12 (get s15 12 &&& get s15 15)).advancePC
  have p16 : At e s16 16 := (p15.write (d := 12) (by decide) _).next
  have w15 := quietStep (i := ⟨15,by decide⟩) ha p15.frame p15.pc rfl rfl
    (show eval a.preset e.prog 15 s15 = s16 from regAnd _ _ 12 15) ⟨rfl,rfl⟩
  let s17 := (put s16 12 (get s16 12 + get s16 13)).advancePC
  have p17 : At e s17 17 := (p16.write (d := 12) (by decide) _).next
  have w16 := quietStep (i := ⟨16,by decide⟩) ha p16.frame p16.pc rfl rfl
    (show eval a.preset e.prog 16 s16 = s17 from addRegStep ..) ⟨rfl,rfl⟩
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w5 w6) w7) w8) w9) w10) w11) w12) w13) w14) w15) w16)
  refine ⟨s17,p17,?_,all⟩
  · skip
    have m1 := he.mask1
    rw [field,SeenSize.ethRead_eq] at m1
    have m2 := he.mask2
    rw [field,SeenSize.ethRead_eq] at m2
    simp (config := {decide := true}) only [getPutSame,getPutOther,getNext,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15,s16,s17,hb,Lantern.Reference.PayloadVote.word,field,SeenSize.ethRead_eq,u64At,nibbles,pairs,merge,mask1,mask2,m1,m2] <;> rfl

end Lantern.Proofs.ARM64.lantern_payload_vote
