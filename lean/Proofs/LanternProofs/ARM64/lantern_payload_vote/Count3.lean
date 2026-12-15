import LanternProofs.ARM64.lantern_payload_vote.Group3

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

def count3Trace (e : Env) (a : Args) :=
  [quietEvent e 107,
   quietEvent e 108,
   readEvent e 109 (a.view+16),
   quietEvent e 110,
   quietEvent e 111,
   quietEvent e 112,
   quietEvent e 113,
   quietEvent e 114,
   readEvent e 115 (a.view+24),
   quietEvent e 116,
   quietEvent e 117,
   quietEvent e 118,
   quietEvent e 119]

theorem doCount3 {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) {s107 : State}
    (p107 : At e s107 107)
    (hb : get s107 12 = nibbles (matching m a 3))
    (hi : get s107 10 = accumulate m a 3) :
    ∃ t, At e t 120 ∧
      get t 10 = accumulate m a 4 ∧
      Fragment e s107 t (count3Trace e a) := by
  let s108 := (put s107 13 (get s107 12)).advancePC
  have p108 : At e s108 108 := (p107.write (d := 13) (by decide) _).next
  have w107 := quietStep (i := ⟨107,by decide⟩) ha p107.frame p107.pc rfl rfl
    (show eval a.preset e.prog 107 s107 = s108 from regCopy _ _ 13 12) ⟨rfl,rfl⟩
  let s109 := (put s108 13 (get s108 13 >>> 4)).advancePC
  have p109 : At e s109 109 := (p108.write (d := 13) (by decide) _).next
  have w108 := quietStep (i := ⟨108,by decide⟩) ha p108.frame p108.pc rfl rfl
    (show eval a.preset e.prog 108 s108 = s109 from rfl) ⟨rfl,rfl⟩
  let s110 := (put s109 15 (addr (u64At m (a.view+16)))).advancePC
  have p110 : At e s110 110 := (p109.write (d := 15) (by decide) _).next
  have w109 := readWordStep (i := ⟨109,by decide⟩) ha p109 (reg := 15) (off := 16) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s111 := (put s110 13 (get s110 13 &&& get s110 15)).advancePC
  have p111 : At e s111 111 := (p110.write (d := 13) (by decide) _).next
  have w110 := quietStep (i := ⟨110,by decide⟩) ha p110.frame p110.pc rfl rfl
    (show eval a.preset e.prog 110 s110 = s111 from regAnd _ _ 13 15) ⟨rfl,rfl⟩
  let s112 := (put s111 12 (get s111 12 &&& get s111 15)).advancePC
  have p112 : At e s112 112 := (p111.write (d := 12) (by decide) _).next
  have w111 := quietStep (i := ⟨111,by decide⟩) ha p111.frame p111.pc rfl rfl
    (show eval a.preset e.prog 111 s111 = s112 from regAnd _ _ 12 15) ⟨rfl,rfl⟩
  let s113 := (put s112 12 (get s112 12 + get s112 13)).advancePC
  have p113 : At e s113 113 := (p112.write (d := 12) (by decide) _).next
  have w112 := quietStep (i := ⟨112,by decide⟩) ha p112.frame p112.pc rfl rfl
    (show eval a.preset e.prog 112 s112 = s113 from addRegStep ..) ⟨rfl,rfl⟩
  let s114 := (put s113 13 (get s113 12)).advancePC
  have p114 : At e s114 114 := (p113.write (d := 13) (by decide) _).next
  have w113 := quietStep (i := ⟨113,by decide⟩) ha p113.frame p113.pc rfl rfl
    (show eval a.preset e.prog 113 s113 = s114 from regCopy _ _ 13 12) ⟨rfl,rfl⟩
  let s115 := (put s114 13 (get s114 13 >>> 8)).advancePC
  have p115 : At e s115 115 := (p114.write (d := 13) (by decide) _).next
  have w114 := quietStep (i := ⟨114,by decide⟩) ha p114.frame p114.pc rfl rfl
    (show eval a.preset e.prog 114 s114 = s115 from rfl) ⟨rfl,rfl⟩
  let s116 := (put s115 15 (addr (u64At m (a.view+24)))).advancePC
  have p116 : At e s116 116 := (p115.write (d := 15) (by decide) _).next
  have w115 := readWordStep (i := ⟨115,by decide⟩) ha p115 (reg := 15) (off := 24) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s117 := (put s116 13 (get s116 13 &&& get s116 15)).advancePC
  have p117 : At e s117 117 := (p116.write (d := 13) (by decide) _).next
  have w116 := quietStep (i := ⟨116,by decide⟩) ha p116.frame p116.pc rfl rfl
    (show eval a.preset e.prog 116 s116 = s117 from regAnd _ _ 13 15) ⟨rfl,rfl⟩
  let s118 := (put s117 12 (get s117 12 &&& get s117 15)).advancePC
  have p118 : At e s118 118 := (p117.write (d := 12) (by decide) _).next
  have w117 := quietStep (i := ⟨117,by decide⟩) ha p117.frame p117.pc rfl rfl
    (show eval a.preset e.prog 117 s117 = s118 from regAnd _ _ 12 15) ⟨rfl,rfl⟩
  let s119 := (put s118 12 (get s118 12 + get s118 13)).advancePC
  have p119 : At e s119 119 := (p118.write (d := 12) (by decide) _).next
  have w118 := quietStep (i := ⟨118,by decide⟩) ha p118.frame p118.pc rfl rfl
    (show eval a.preset e.prog 118 s118 = s119 from addRegStep ..) ⟨rfl,rfl⟩
  let s120 := (put s119 10 (get s119 10 + get s119 12)).advancePC
  have p120 : At e s120 120 := (p119.write (d := 10) (by decide) _).next
  have w119 := quietStep (i := ⟨119,by decide⟩) ha p119.frame p119.pc rfl rfl
    (show eval a.preset e.prog 119 s119 = s120 from addRegStep ..) ⟨rfl,rfl⟩
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w107 w108) w109) w110) w111) w112) w113) w114) w115) w116) w117) w118) w119)
  refine ⟨s120,p120,?_,all⟩
  · skip
    rw [accumulate]
    have m4 := he.mask4
    rw [field,SeenSize.ethRead_eq] at m4
    have m8 := he.mask8
    rw [field,SeenSize.ethRead_eq] at m8
    simp (config := {decide := true}) only [getPutSame,getPutOther,getNext,s108,s109,s110,s111,s112,s113,s114,s115,s116,s117,s118,s119,s120,hb,hi,Lantern.Reference.PayloadVote.word,field,SeenSize.ethRead_eq,u64At,packed,octets,merge,mask4,mask8,m4,m8] <;> rfl

end Lantern.Proofs.ARM64.lantern_payload_vote
