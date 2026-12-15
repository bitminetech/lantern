import LanternProofs.ARM64.lantern_payload_vote.Group2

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

def count2Trace (e : Env) (a : Args) :=
  [quietEvent e 77,
   quietEvent e 78,
   readEvent e 79 (a.view+16),
   quietEvent e 80,
   quietEvent e 81,
   quietEvent e 82,
   quietEvent e 83,
   quietEvent e 84,
   readEvent e 85 (a.view+24),
   quietEvent e 86,
   quietEvent e 87,
   quietEvent e 88,
   quietEvent e 89]

theorem doCount2 {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) {s77 : State}
    (p77 : At e s77 77)
    (hb : get s77 12 = nibbles (matching m a 2))
    (hi : get s77 10 = accumulate m a 2) :
    ∃ t, At e t 90 ∧
      get t 10 = accumulate m a 3 ∧
      Fragment e s77 t (count2Trace e a) := by
  let s78 := (put s77 13 (get s77 12)).advancePC
  have p78 : At e s78 78 := (p77.write (d := 13) (by decide) _).next
  have w77 := quietStep (i := ⟨77,by decide⟩) ha p77.frame p77.pc rfl rfl
    (show eval a.preset e.prog 77 s77 = s78 from regCopy _ _ 13 12) ⟨rfl,rfl⟩
  let s79 := (put s78 13 (get s78 13 >>> 4)).advancePC
  have p79 : At e s79 79 := (p78.write (d := 13) (by decide) _).next
  have w78 := quietStep (i := ⟨78,by decide⟩) ha p78.frame p78.pc rfl rfl
    (show eval a.preset e.prog 78 s78 = s79 from rfl) ⟨rfl,rfl⟩
  let s80 := (put s79 15 (addr (u64At m (a.view+16)))).advancePC
  have p80 : At e s80 80 := (p79.write (d := 15) (by decide) _).next
  have w79 := readWordStep (i := ⟨79,by decide⟩) ha p79 (reg := 15) (off := 16) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s81 := (put s80 13 (get s80 13 &&& get s80 15)).advancePC
  have p81 : At e s81 81 := (p80.write (d := 13) (by decide) _).next
  have w80 := quietStep (i := ⟨80,by decide⟩) ha p80.frame p80.pc rfl rfl
    (show eval a.preset e.prog 80 s80 = s81 from regAnd _ _ 13 15) ⟨rfl,rfl⟩
  let s82 := (put s81 12 (get s81 12 &&& get s81 15)).advancePC
  have p82 : At e s82 82 := (p81.write (d := 12) (by decide) _).next
  have w81 := quietStep (i := ⟨81,by decide⟩) ha p81.frame p81.pc rfl rfl
    (show eval a.preset e.prog 81 s81 = s82 from regAnd _ _ 12 15) ⟨rfl,rfl⟩
  let s83 := (put s82 12 (get s82 12 + get s82 13)).advancePC
  have p83 : At e s83 83 := (p82.write (d := 12) (by decide) _).next
  have w82 := quietStep (i := ⟨82,by decide⟩) ha p82.frame p82.pc rfl rfl
    (show eval a.preset e.prog 82 s82 = s83 from addRegStep ..) ⟨rfl,rfl⟩
  let s84 := (put s83 13 (get s83 12)).advancePC
  have p84 : At e s84 84 := (p83.write (d := 13) (by decide) _).next
  have w83 := quietStep (i := ⟨83,by decide⟩) ha p83.frame p83.pc rfl rfl
    (show eval a.preset e.prog 83 s83 = s84 from regCopy _ _ 13 12) ⟨rfl,rfl⟩
  let s85 := (put s84 13 (get s84 13 >>> 8)).advancePC
  have p85 : At e s85 85 := (p84.write (d := 13) (by decide) _).next
  have w84 := quietStep (i := ⟨84,by decide⟩) ha p84.frame p84.pc rfl rfl
    (show eval a.preset e.prog 84 s84 = s85 from rfl) ⟨rfl,rfl⟩
  let s86 := (put s85 15 (addr (u64At m (a.view+24)))).advancePC
  have p86 : At e s86 86 := (p85.write (d := 15) (by decide) _).next
  have w85 := readWordStep (i := ⟨85,by decide⟩) ha p85 (reg := 15) (off := 24) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s87 := (put s86 13 (get s86 13 &&& get s86 15)).advancePC
  have p87 : At e s87 87 := (p86.write (d := 13) (by decide) _).next
  have w86 := quietStep (i := ⟨86,by decide⟩) ha p86.frame p86.pc rfl rfl
    (show eval a.preset e.prog 86 s86 = s87 from regAnd _ _ 13 15) ⟨rfl,rfl⟩
  let s88 := (put s87 12 (get s87 12 &&& get s87 15)).advancePC
  have p88 : At e s88 88 := (p87.write (d := 12) (by decide) _).next
  have w87 := quietStep (i := ⟨87,by decide⟩) ha p87.frame p87.pc rfl rfl
    (show eval a.preset e.prog 87 s87 = s88 from regAnd _ _ 12 15) ⟨rfl,rfl⟩
  let s89 := (put s88 12 (get s88 12 + get s88 13)).advancePC
  have p89 : At e s89 89 := (p88.write (d := 12) (by decide) _).next
  have w88 := quietStep (i := ⟨88,by decide⟩) ha p88.frame p88.pc rfl rfl
    (show eval a.preset e.prog 88 s88 = s89 from addRegStep ..) ⟨rfl,rfl⟩
  let s90 := (put s89 10 (get s89 10 + get s89 12)).advancePC
  have p90 : At e s90 90 := (p89.write (d := 10) (by decide) _).next
  have w89 := quietStep (i := ⟨89,by decide⟩) ha p89.frame p89.pc rfl rfl
    (show eval a.preset e.prog 89 s89 = s90 from addRegStep ..) ⟨rfl,rfl⟩
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w77 w78) w79) w80) w81) w82) w83) w84) w85) w86) w87) w88) w89)
  refine ⟨s90,p90,?_,all⟩
  · skip
    rw [accumulate]
    have m4 := he.mask4
    rw [field,SeenSize.ethRead_eq] at m4
    have m8 := he.mask8
    rw [field,SeenSize.ethRead_eq] at m8
    simp (config := {decide := true}) only [getPutSame,getPutOther,getNext,s78,s79,s80,s81,s82,s83,s84,s85,s86,s87,s88,s89,s90,hb,hi,Lantern.Reference.PayloadVote.word,field,SeenSize.ethRead_eq,u64At,packed,octets,merge,mask4,mask8,m4,m8] <;> rfl

end Lantern.Proofs.ARM64.lantern_payload_vote
