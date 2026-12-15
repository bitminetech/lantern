import LanternProofs.ARM64.lantern_payload_vote.Read4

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

def group4Trace (e : Env) (a : Args) :=
  [quietEvent e 125,
   quietEvent e 126,
   readEvent e 127 (a.view+0),
   quietEvent e 128,
   quietEvent e 129,
   quietEvent e 130,
   quietEvent e 131,
   quietEvent e 132,
   readEvent e 133 (a.view+8),
   quietEvent e 134,
   quietEvent e 135,
   quietEvent e 136]

theorem doGroup4 {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) {s125 : State}
    (p125 : At e s125 125)
    (hb : get s125 12 = matching m a 4)
    (hi : get s125 10 = accumulate m a 4) :
    ∃ t, At e t 137 ∧
      get t 12 = nibbles (matching m a 4) ∧
      get t 10 = accumulate m a 4 ∧
      Fragment e s125 t (group4Trace e a) := by
  let s126 := (put s125 13 (get s125 12)).advancePC
  have p126 : At e s126 126 := (p125.write (d := 13) (by decide) _).next
  have w125 := quietStep (i := ⟨125,by decide⟩) ha p125.frame p125.pc rfl rfl
    (show eval a.preset e.prog 125 s125 = s126 from regCopy _ _ 13 12) ⟨rfl,rfl⟩
  let s127 := (put s126 13 (get s126 13 >>> 1)).advancePC
  have p127 : At e s127 127 := (p126.write (d := 13) (by decide) _).next
  have w126 := quietStep (i := ⟨126,by decide⟩) ha p126.frame p126.pc rfl rfl
    (show eval a.preset e.prog 126 s126 = s127 from rfl) ⟨rfl,rfl⟩
  let s128 := (put s127 15 (addr (u64At m (a.view+0)))).advancePC
  have p128 : At e s128 128 := (p127.write (d := 15) (by decide) _).next
  have w127 := readWordStep (i := ⟨127,by decide⟩) ha p127 (reg := 15) (off := 0) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s129 := (put s128 13 (get s128 13 &&& get s128 15)).advancePC
  have p129 : At e s129 129 := (p128.write (d := 13) (by decide) _).next
  have w128 := quietStep (i := ⟨128,by decide⟩) ha p128.frame p128.pc rfl rfl
    (show eval a.preset e.prog 128 s128 = s129 from regAnd _ _ 13 15) ⟨rfl,rfl⟩
  let s130 := (put s129 12 (get s129 12 &&& get s129 15)).advancePC
  have p130 : At e s130 130 := (p129.write (d := 12) (by decide) _).next
  have w129 := quietStep (i := ⟨129,by decide⟩) ha p129.frame p129.pc rfl rfl
    (show eval a.preset e.prog 129 s129 = s130 from regAnd _ _ 12 15) ⟨rfl,rfl⟩
  let s131 := (put s130 12 (get s130 12 + get s130 13)).advancePC
  have p131 : At e s131 131 := (p130.write (d := 12) (by decide) _).next
  have w130 := quietStep (i := ⟨130,by decide⟩) ha p130.frame p130.pc rfl rfl
    (show eval a.preset e.prog 130 s130 = s131 from addRegStep ..) ⟨rfl,rfl⟩
  let s132 := (put s131 13 (get s131 12)).advancePC
  have p132 : At e s132 132 := (p131.write (d := 13) (by decide) _).next
  have w131 := quietStep (i := ⟨131,by decide⟩) ha p131.frame p131.pc rfl rfl
    (show eval a.preset e.prog 131 s131 = s132 from regCopy _ _ 13 12) ⟨rfl,rfl⟩
  let s133 := (put s132 13 (get s132 13 >>> 2)).advancePC
  have p133 : At e s133 133 := (p132.write (d := 13) (by decide) _).next
  have w132 := quietStep (i := ⟨132,by decide⟩) ha p132.frame p132.pc rfl rfl
    (show eval a.preset e.prog 132 s132 = s133 from rfl) ⟨rfl,rfl⟩
  let s134 := (put s133 15 (addr (u64At m (a.view+8)))).advancePC
  have p134 : At e s134 134 := (p133.write (d := 15) (by decide) _).next
  have w133 := readWordStep (i := ⟨133,by decide⟩) ha p133 (reg := 15) (off := 8) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s135 := (put s134 13 (get s134 13 &&& get s134 15)).advancePC
  have p135 : At e s135 135 := (p134.write (d := 13) (by decide) _).next
  have w134 := quietStep (i := ⟨134,by decide⟩) ha p134.frame p134.pc rfl rfl
    (show eval a.preset e.prog 134 s134 = s135 from regAnd _ _ 13 15) ⟨rfl,rfl⟩
  let s136 := (put s135 12 (get s135 12 &&& get s135 15)).advancePC
  have p136 : At e s136 136 := (p135.write (d := 12) (by decide) _).next
  have w135 := quietStep (i := ⟨135,by decide⟩) ha p135.frame p135.pc rfl rfl
    (show eval a.preset e.prog 135 s135 = s136 from regAnd _ _ 12 15) ⟨rfl,rfl⟩
  let s137 := (put s136 12 (get s136 12 + get s136 13)).advancePC
  have p137 : At e s137 137 := (p136.write (d := 12) (by decide) _).next
  have w136 := quietStep (i := ⟨136,by decide⟩) ha p136.frame p136.pc rfl rfl
    (show eval a.preset e.prog 136 s136 = s137 from addRegStep ..) ⟨rfl,rfl⟩
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w125 w126) w127) w128) w129) w130) w131) w132) w133) w134) w135) w136)
  refine ⟨s137,p137,?_,?_,all⟩
  · skip
    have m1 := he.mask1
    rw [field,SeenSize.ethRead_eq] at m1
    have m2 := he.mask2
    rw [field,SeenSize.ethRead_eq] at m2
    simp (config := {decide := true}) only [getPutSame,getPutOther,getNext,s126,s127,s128,s129,s130,s131,s132,s133,s134,s135,s136,s137,hb,hi,Lantern.Reference.PayloadVote.word,field,SeenSize.ethRead_eq,u64At,nibbles,pairs,merge,mask1,mask2,m1,m2] <;> rfl
  · skip
    have m1 := he.mask1
    rw [field,SeenSize.ethRead_eq] at m1
    have m2 := he.mask2
    rw [field,SeenSize.ethRead_eq] at m2
    simp (config := {decide := true}) only [getPutSame,getPutOther,getNext,s126,s127,s128,s129,s130,s131,s132,s133,s134,s135,s136,s137,hb,hi,Lantern.Reference.PayloadVote.word,field,SeenSize.ethRead_eq,u64At,nibbles,pairs,merge,mask1,mask2,m1,m2] <;> rfl

end Lantern.Proofs.ARM64.lantern_payload_vote
