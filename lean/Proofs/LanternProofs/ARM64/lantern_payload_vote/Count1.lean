import LanternProofs.ARM64.lantern_payload_vote.Group1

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

def count1Trace (e : Env) (a : Args) :=
  [quietEvent e 47,
   quietEvent e 48,
   readEvent e 49 (a.view+16),
   quietEvent e 50,
   quietEvent e 51,
   quietEvent e 52,
   quietEvent e 53,
   quietEvent e 54,
   readEvent e 55 (a.view+24),
   quietEvent e 56,
   quietEvent e 57,
   quietEvent e 58,
   quietEvent e 59]

theorem doCount1 {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) {s47 : State}
    (p47 : At e s47 47)
    (hb : get s47 12 = nibbles (matching m a 1))
    (hi : get s47 10 = accumulate m a 1) :
    ∃ t, At e t 60 ∧
      get t 10 = accumulate m a 2 ∧
      Fragment e s47 t (count1Trace e a) := by
  let s48 := (put s47 13 (get s47 12)).advancePC
  have p48 : At e s48 48 := (p47.write (d := 13) (by decide) _).next
  have w47 := quietStep (i := ⟨47,by decide⟩) ha p47.frame p47.pc rfl rfl
    (show eval a.preset e.prog 47 s47 = s48 from regCopy _ _ 13 12) ⟨rfl,rfl⟩
  let s49 := (put s48 13 (get s48 13 >>> 4)).advancePC
  have p49 : At e s49 49 := (p48.write (d := 13) (by decide) _).next
  have w48 := quietStep (i := ⟨48,by decide⟩) ha p48.frame p48.pc rfl rfl
    (show eval a.preset e.prog 48 s48 = s49 from rfl) ⟨rfl,rfl⟩
  let s50 := (put s49 15 (addr (u64At m (a.view+16)))).advancePC
  have p50 : At e s50 50 := (p49.write (d := 15) (by decide) _).next
  have w49 := readWordStep (i := ⟨49,by decide⟩) ha p49 (reg := 15) (off := 16) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s51 := (put s50 13 (get s50 13 &&& get s50 15)).advancePC
  have p51 : At e s51 51 := (p50.write (d := 13) (by decide) _).next
  have w50 := quietStep (i := ⟨50,by decide⟩) ha p50.frame p50.pc rfl rfl
    (show eval a.preset e.prog 50 s50 = s51 from regAnd _ _ 13 15) ⟨rfl,rfl⟩
  let s52 := (put s51 12 (get s51 12 &&& get s51 15)).advancePC
  have p52 : At e s52 52 := (p51.write (d := 12) (by decide) _).next
  have w51 := quietStep (i := ⟨51,by decide⟩) ha p51.frame p51.pc rfl rfl
    (show eval a.preset e.prog 51 s51 = s52 from regAnd _ _ 12 15) ⟨rfl,rfl⟩
  let s53 := (put s52 12 (get s52 12 + get s52 13)).advancePC
  have p53 : At e s53 53 := (p52.write (d := 12) (by decide) _).next
  have w52 := quietStep (i := ⟨52,by decide⟩) ha p52.frame p52.pc rfl rfl
    (show eval a.preset e.prog 52 s52 = s53 from addRegStep ..) ⟨rfl,rfl⟩
  let s54 := (put s53 13 (get s53 12)).advancePC
  have p54 : At e s54 54 := (p53.write (d := 13) (by decide) _).next
  have w53 := quietStep (i := ⟨53,by decide⟩) ha p53.frame p53.pc rfl rfl
    (show eval a.preset e.prog 53 s53 = s54 from regCopy _ _ 13 12) ⟨rfl,rfl⟩
  let s55 := (put s54 13 (get s54 13 >>> 8)).advancePC
  have p55 : At e s55 55 := (p54.write (d := 13) (by decide) _).next
  have w54 := quietStep (i := ⟨54,by decide⟩) ha p54.frame p54.pc rfl rfl
    (show eval a.preset e.prog 54 s54 = s55 from rfl) ⟨rfl,rfl⟩
  let s56 := (put s55 15 (addr (u64At m (a.view+24)))).advancePC
  have p56 : At e s56 56 := (p55.write (d := 15) (by decide) _).next
  have w55 := readWordStep (i := ⟨55,by decide⟩) ha p55 (reg := 15) (off := 24) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s57 := (put s56 13 (get s56 13 &&& get s56 15)).advancePC
  have p57 : At e s57 57 := (p56.write (d := 13) (by decide) _).next
  have w56 := quietStep (i := ⟨56,by decide⟩) ha p56.frame p56.pc rfl rfl
    (show eval a.preset e.prog 56 s56 = s57 from regAnd _ _ 13 15) ⟨rfl,rfl⟩
  let s58 := (put s57 12 (get s57 12 &&& get s57 15)).advancePC
  have p58 : At e s58 58 := (p57.write (d := 12) (by decide) _).next
  have w57 := quietStep (i := ⟨57,by decide⟩) ha p57.frame p57.pc rfl rfl
    (show eval a.preset e.prog 57 s57 = s58 from regAnd _ _ 12 15) ⟨rfl,rfl⟩
  let s59 := (put s58 12 (get s58 12 + get s58 13)).advancePC
  have p59 : At e s59 59 := (p58.write (d := 12) (by decide) _).next
  have w58 := quietStep (i := ⟨58,by decide⟩) ha p58.frame p58.pc rfl rfl
    (show eval a.preset e.prog 58 s58 = s59 from addRegStep ..) ⟨rfl,rfl⟩
  let s60 := (put s59 10 (get s59 10 + get s59 12)).advancePC
  have p60 : At e s60 60 := (p59.write (d := 10) (by decide) _).next
  have w59 := quietStep (i := ⟨59,by decide⟩) ha p59.frame p59.pc rfl rfl
    (show eval a.preset e.prog 59 s59 = s60 from addRegStep ..) ⟨rfl,rfl⟩
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w47 w48) w49) w50) w51) w52) w53) w54) w55) w56) w57) w58) w59)
  refine ⟨s60,p60,?_,all⟩
  · skip
    rw [accumulate]
    have m4 := he.mask4
    rw [field,SeenSize.ethRead_eq] at m4
    have m8 := he.mask8
    rw [field,SeenSize.ethRead_eq] at m8
    simp (config := {decide := true}) only [getPutSame,getPutOther,getNext,s48,s49,s50,s51,s52,s53,s54,s55,s56,s57,s58,s59,s60,hb,hi,Lantern.Reference.PayloadVote.word,field,SeenSize.ethRead_eq,u64At,packed,octets,merge,mask4,mask8,m4,m8] <;> rfl

end Lantern.Proofs.ARM64.lantern_payload_vote
